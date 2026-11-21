/** Reference composition for the experiment's macOS-only native Bash deployment. */
import { isDeepStrictEqual } from 'node:util'
import type { Context } from '@deepseek-ai/cordis'
import { SandboxUnavailableError } from '@deepseek-ai/dsh-sandbox'
import type { SandboxPolicy } from '@deepseek-ai/dsh-sandbox'
import LocalSandboxProvider from '@deepseek-ai/dsh-sandbox-local'
import type {} from '@deepseek-ai/dsh-sandbox-policy'
import type {} from '@deepseek-ai/dsh-tools'

export const seatbeltExecutable = '/usr/bin/sandbox-exec'
export const networkGuardCode = 'NETWORK_SANDBOX_REQUIRED'

/** Add a trusted startup allowlist to the existing native Seatbelt file profile. */
export function networkSeatbeltProvider(allowedPorts: readonly number[]): typeof LocalSandboxProvider {
  for (const port of allowedPorts) {
    if (!Number.isInteger(port) || port < 1 || port > 65535) {
      throw new RangeError('Network sandbox ports must be integers from 1 to 65535')
    }
  }
  const networkRules = [
    '(deny network*)',
    ...[...new Set(allowedPorts)].map(port => `(allow network-outbound (remote tcp "localhost:${port}"))`),
  ].join('\n')

  return class NetworkSeatbelt extends LocalSandboxProvider {
    override async confine(command: readonly string[], policy: SandboxPolicy, signal?: AbortSignal) {
      if (process.platform !== 'darwin') {
        throw new SandboxUnavailableError(policy.mode, 'This network policy requires macOS Seatbelt')
      }
      const wrapped = await super.confine(command, policy, signal)
      const [runner, flag, profile, separator, ...inner] = wrapped.argv
      if ((runner !== 'sandbox-exec' && runner !== seatbeltExecutable)
        || flag !== '-p' || profile === undefined || separator !== '--'
        || wrapped.enforcement !== 'full' || !isDeepStrictEqual(inner, command)) {
        throw new SandboxUnavailableError(policy.mode, 'No native Seatbelt profile for network isolation')
      }
      return {
        ...wrapped,
        argv: [seatbeltExecutable, '-p', profile + '\n' + networkRules, '--', ...inner],
      }
    }
  }
}

/** Gate the native Bash tool before it can use an unconfined executor mode. */
export function installBashNetworkGuard(ctx: Context): void {
  ctx.tools.guard(exec => {
    if (exec.name !== 'bash') return undefined
    const policy = ctx.sandboxPolicy.resolve(exec.agent === undefined ? {} : { session: exec.agent.session })
    const args = exec.arguments
    const override = typeof args === 'object' && args !== null && Object.hasOwn(args, 'sandbox_permissions')
    if (policy.mode !== 'danger-full-access' && !override) return undefined
    return {
      reason: 'This Bash deployment requires its network sandbox and disallows sandbox overrides',
      info: { name: 'NetworkSandboxRequired', code: networkGuardCode },
    }
  })
}
