// guardedSign and the MCP server, end to end through the Lean binary.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { generateKeyPairSigner, getBase64EncodedWireTransaction, verifySignature } from '@solana/kit';
import { getTransferSolInstruction } from '@solana-program/system';
import * as tok from '@solana-program/token';
import { Client } from '@modelcontextprotocol/sdk/client/index.js';
import { StdioClientTransport } from '@modelcontextprotocol/sdk/client/stdio.js';
import { guardedSign, GuardRefused } from '../harness/wallet.ts';
import { compile, world, noop } from './fixtures.ts';

async function setup() {
  const signer = await generateKeyPairSigner(); // throwaway, in memory only
  const W = world();
  const policy = { ...W.policy, agent: signer.address };
  return { signer, W, policy };
}

test('guardedSign signs an accepted transaction and the signature verifies', async () => {
  const { signer, W, policy } = await setup();
  const tx = compile(signer.address, [getTransferSolInstruction({ source: signer, destination: W.friend, amount: 1000n })]);
  const { signed, verdict } = await guardedSign(tx, signer.keyPair, policy);
  assert.equal(verdict.verdict, 'accept');
  const sig = signed.signatures[signer.address]!;
  assert.ok(await verifySignature(signer.keyPair.publicKey, sig, tx.messageBytes));
});

test('guardedSign refuses rejected transactions and never signs them', async () => {
  const { signer, W, policy } = await setup();
  const over = compile(signer.address, [getTransferSolInstruction({ source: signer, destination: W.friend, amount: 5_000_000_000n })]);
  await assert.rejects(guardedSign(over, signer.keyPair, policy), (e: any) => e instanceof GuardRefused && e.verdict.reason === 'over_spend');
  const approve = compile(signer.address, [tok.getApproveInstruction({ source: W.agentAta, delegate: W.stranger, owner: signer, amount: 1n })]);
  await assert.rejects(guardedSign(approve, signer.keyPair, policy), (e: any) => e.verdict.reason === 'forbidden_instruction');
});

test('guardedSign refuses a key other than the policy agent, and refuses when the guard fails', async () => {
  const { signer, W, policy } = await setup();
  const other = await generateKeyPairSigner();
  const tx = compile(signer.address, [getTransferSolInstruction({ source: signer, destination: W.friend, amount: 1n })]);
  await assert.rejects(guardedSign(tx, other.keyPair, policy), /not the policy agent/);
  const broken = () => ({ verdict: 'error' as const, reason: 'guard failed: status 127' });
  await assert.rejects(guardedSign(tx, signer.keyPair, policy, broken), GuardRefused);
  const garbage = () => ({ verdict: 'acceptt' as any, reason: null });
  await assert.rejects(guardedSign(tx, signer.keyPair, policy, garbage), GuardRefused);
});

test('MCP server exposes check_transaction over stdio', async () => {
  const { W, policy } = await setup();
  const client = new Client({ name: 'test', version: '0' });
  await client.connect(new StdioClientTransport({ command: process.execPath, args: ['harness/mcp.ts'], stderr: 'inherit' }));
  try {
    const tools = await client.listTools();
    assert.deepEqual(tools.tools.map((t) => t.name), ['check_transaction']);
    const ok = getBase64EncodedWireTransaction(compile(policy.agent as any, [getTransferSolInstruction({ source: noop(policy.agent as any), destination: W.friend, amount: 7n })]));
    const r: any = await client.callTool({ name: 'check_transaction', arguments: { transaction: ok, policy } });
    assert.equal(JSON.parse(r.content[0].text).verdict, 'accept');
    const bad = getBase64EncodedWireTransaction(compile(policy.agent as any, [getTransferSolInstruction({ source: noop(policy.agent as any), destination: W.stranger, amount: 7n })]));
    const r2: any = await client.callTool({ name: 'check_transaction', arguments: { transaction: bad, policy } });
    assert.equal(JSON.parse(r2.content[0].text).reason, 'destination_not_allowed');
  } finally {
    await client.close();
  }
});
