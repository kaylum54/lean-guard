// Thin client for the Lean checker binary. Every failure path refuses (fail closed).
import { spawnSync } from 'node:child_process';
import { mkdtempSync, writeFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

export type Policy = {
  agent: string;
  programs: string[];
  solCap: string | number;
  tokenCaps?: Record<string, string | number>;
  tokenAccounts?: Record<string, string>; // registered source token account -> mint
  destinations: string[];
  maxCuPrice: string | number;
  // Recorded escrow payouts (G6); escrowData is the escrow account's data (base64) read from chain.
  payouts?: { escrow: string; commitment: string; committer: string; payTo: string; payToAccount: string; amount: string | number; escrowData: string }[];
  // A fee payer other than the agent (signs first, pays the fee); the agent signs second (G4d).
  feePayer?: string;
  // Recorded intents (G8, G9): exact burns, associated token accounts the agent may create, escrow commits.
  burns?: { account: string; mint: string; amount: string | number }[];
  atas?: { ata: string; owner: string; mint: string; size: string | number }[]; // size: the account's data length
  commits?: { escrow: string; payTo: string; proofHash: string; salt: string; escrowData: string }[]; // hashes: 64 hex
};

export type Verdict = {
  verdict: 'accept' | 'reject' | 'error';
  reason: string | null;
  program_ids?: string[];
  spends?: { asset: string; amount: string }[];
  max_fee_lamports?: string | null;
};

const repo = resolve(fileURLToPath(import.meta.url), '../..');
const toWsl = (p: string) => p.replace(/^([A-Za-z]):[\\/]/, (_, d) => `/mnt/${d.toLowerCase()}/`).replace(/\\/g, '/');

// The binary is a Linux build (made in WSL). On Windows we reach it through `wsl`.
function command(args: string[]): [string, string[]] {
  const bin = process.env.LEAN_GUARD_BIN ?? join(repo, '.lake/build/bin/lean-guard');
  if (process.platform === 'win32') {
    return ['wsl', ['-d', 'Ubuntu', '--', toWsl(bin), ...args.map((a) => (/^[A-Za-z]:[\\/]/.test(a) ? toWsl(a) : a))]];
  }
  return [bin, args];
}

export function run(args: string[], input: string) {
  const [cmd, argv] = command(args);
  return spawnSync(cmd, argv, { input, encoding: 'utf8', maxBuffer: 1 << 28, env: { ...process.env, MSYS_NO_PATHCONV: '1' } });
}

function withPolicyFile<T>(policy: Policy, f: (path: string) => T): T {
  // Temp files live inside the repo's .lake so WSL can always read them through /mnt/c.
  const dir = mkdtempSync(join(process.platform === 'win32' ? join(repo, '.lake') : tmpdir(), 'policy-'));
  const path = join(dir, 'policy.json');
  writeFileSync(path, JSON.stringify(policy));
  try { return f(path); } finally { rmSync(dir, { recursive: true, force: true }); }
}

/** Check many base64 wire transactions in one process. */
export function checkMany(policy: Policy, txs: string[]): Verdict[] {
  return withPolicyFile(policy, (path) => {
    const r = run(['--batch', path], txs.join('\n') + '\n');
    const lines = (r.stdout ?? '').split('\n').filter((l) => l.trim());
    if (r.status !== 0 || lines.length !== txs.length) {
      return txs.map(() => ({ verdict: 'error' as const, reason: `guard failed: status ${r.status} ${r.stderr ?? r.error ?? ''}`.trim() }));
    }
    return lines.map((l) => {
      try { return JSON.parse(l) as Verdict; } catch { return { verdict: 'error' as const, reason: 'unparseable guard output' }; }
    });
  });
}

export function checkTransaction(policy: Policy, txBase64: string): Verdict {
  return checkMany(policy, [txBase64])[0];
}

/** Decode many base64 wire transactions with the Lean decoder (for differential tests). */
export function decodeMany(txs: string[]): any[] {
  const r = run(['--decode'], txs.join('\n') + '\n');
  if (r.status !== 0) throw new Error(`decode failed: ${r.stderr}`);
  return r.stdout.split('\n').filter((l) => l.trim()).map((l) => JSON.parse(l));
}
