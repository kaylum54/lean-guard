// MCP server (stdio) exposing check_transaction. Advisory: it never signs and holds no keys.
// Enforcement needs the wallet to call guardedSign; an agent that skips this tool is not stopped by it.
import { McpServer } from '@modelcontextprotocol/sdk/server/mcp.js';
import { StdioServerTransport } from '@modelcontextprotocol/sdk/server/stdio.js';
import { readFileSync } from 'node:fs';
import { z } from 'zod';
import { checkTransaction, type Policy } from './guard.ts';

const server = new McpServer({ name: 'lean-guard', version: '0.0.1' });

server.registerTool(
  'check_transaction',
  {
    description:
      'Check a base64 Solana wire transaction against a Lean-proved policy checker before signing. ' +
      'Returns {verdict, reason, program_ids, spends, max_fee_lamports}. Sign only on verdict "accept".',
    inputSchema: {
      transaction: z.string().describe('base64 wire transaction (signatures may be zero-filled)'),
      policy: z.record(z.string(), z.any()).optional().describe('policy object; defaults to LEAN_GUARD_POLICY file'),
    },
  },
  async ({ transaction, policy }) => {
    let p: Policy;
    try {
      p = (policy as Policy) ?? JSON.parse(readFileSync(process.env.LEAN_GUARD_POLICY ?? '', 'utf8'));
    } catch {
      return { content: [{ type: 'text', text: JSON.stringify({ verdict: 'error', reason: 'no policy' }) }], isError: true };
    }
    const v = checkTransaction(p, transaction);
    return { content: [{ type: 'text', text: JSON.stringify(v) }], isError: v.verdict === 'error' };
  },
);

await server.connect(new StdioServerTransport());
