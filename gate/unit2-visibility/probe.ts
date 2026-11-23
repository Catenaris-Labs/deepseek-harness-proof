/**
 * smh probe for unit 2: tool visibility across the global layer, a preset-like
 * scope A, and its child scope B.
 *
 * Each case replays `steps` on a fresh Context with the real ToolsService.
 * Scopes come from the real `createScope`; B is created with `parent: A`, the
 * same `bindScopeParent` link `agent-preset-registry` makes. The probe holds no
 * visibility logic: after every step it reads `get`, `executable` and
 * `definitions` for each viewpoint, and `view` of the last `resolve` snapshot.
 *
 * Translations (ground rule 4):
 * - a registration's label is `<scope><step index>`, stored as the tool's
 *   description, so a read definition maps back to the step that registered it;
 * - `allow: "none"` is `allow: []`, `allow: "x"` is `allow: ["x"]`, null omits it;
 * - an error message maps to a code by its fixed prefix (`global`, `empty`,
 *   `unknown`, `duplicate`); any other error is reported verbatim;
 * - `undo k` awaits the disposer returned by step k;
 * - `rereg k` registers again the very definition object built at step k (a
 *   `reg`), in the same scope, as a plugin reload does; it keeps step k's label;
 * - `close` disposes the last snapshot.
 */
import { Context } from '@deepseek-ai/cordis'
import { createScope } from '@deepseek-ai/dsh-scope'
import SystemPrompt from '@deepseek-ai/dsh-system-prompt'
import ToolRuntime, { defineTool, type ResolvedToolSet, type ToolDefinition } from '@deepseek-ai/dsh-tools'

type ScopeName = 'G' | 'A' | 'B'
type Name = 'x' | 'y'
type Step =
  | { op: 'reg', scope: ScopeName, name: Name }
  | { op: 'restrict', scope: ScopeName, allow: 'none' | Name | null, deny: Name | null }
  | { op: 'undo', step: number }
  | { op: 'snap' }
  | { op: 'rereg', step: number }
  | { op: 'close' }

const NAMES: Name[] = ['x', 'y']

function errorCode(e: unknown): string {
  const m = e instanceof Error ? e.message : String(e)
  if (m.startsWith('tools.restrict() requires a scoped context')) return 'global'
  if (m.startsWith('tools.restrict({}) is a no-op')) return 'empty'
  if (m.startsWith('tools.restrict() names unknown global tool')) return 'unknown'
  if (m.includes('is already registered')) return 'duplicate'
  return `other: ${m}`
}

const label = (d: ToolDefinition | undefined): string | null => d?.description ?? null

async function runCase(steps: Step[]): Promise<unknown[]> {
  const ctx = new Context()
  await ctx.plugin(SystemPrompt)
  await ctx.plugin(ToolRuntime)
  const keyA = {}
  const keyB = {}
  // Mint the scopes from a plugin that injects `tools`, as a real composer does,
  // so the scoped contexts inherit that dependency.
  const ctxOf = { G: ctx } as Record<ScopeName, Context>
  await ctx.plugin({
    name: 'probe-scopes',
    inject: ['tools'],
    apply(c: Context) {
      ctxOf.A = createScope(c, keyA).ctx
      ctxOf.B = createScope(c, keyB, { parent: keyA }).ctx
    },
  })
  const keyOf: Record<ScopeName, object | undefined> = { G: undefined, A: keyA, B: keyB }
  const disposers: ((() => unknown) | undefined)[] = []
  const built: ({ scope: ScopeName, definition: ToolDefinition } | undefined)[] = []
  let snap: ResolvedToolSet | undefined
  const out: unknown[] = []

  for (const [i, step] of steps.entries()) {
    let error: string | null = null
    let disposer: (() => unknown) | undefined
    let definition: ToolDefinition | undefined
    try {
      switch (step.op) {
        case 'reg':
          definition = defineTool({
            name: step.name,
            description: `${step.scope}${i}`,
            parameters: {},
            output: { schema: { type: 'string' }, render: () => [] },
            async execute() { return '' },
          })
          disposer = ctxOf[step.scope].tools.register(definition)
          break
        case 'rereg': {
          const original = built[step.step]
          if (original === undefined) throw new Error('probe: rereg of a step that built no definition')
          disposer = ctxOf[original.scope].tools.register(original.definition)
          break
        }
        case 'close':
          snap?.dispose()
          break
        case 'restrict':
          disposer = ctxOf[step.scope].tools.restrict({
            ...step.allow === null ? {} : { allow: step.allow === 'none' ? [] : [step.allow] },
            ...step.deny === null ? {} : { deny: [step.deny] },
          })
          break
        case 'undo':
          await disposers[step.step]?.()
          break
        case 'snap':
          snap = await ctx.tools.resolve({
            agent: keyB as never,
            modelSelection: {} as never,
            signal: new AbortController().signal,
          })
          break
      }
    } catch (e) {
      error = errorCode(e)
    }
    disposers.push(disposer)
    built.push(step.op === 'reg' && definition !== undefined ? { scope: step.scope, definition } : undefined)

    const views: Record<string, unknown> = {}
    for (const s of ['G', 'A', 'B'] as const) {
      const key = keyOf[s]
      views[s] = {
        get: Object.fromEntries(NAMES.map(n => [n, label(ctx.tools.get(n, key))])),
        exec: Object.fromEntries(NAMES.map(n => [n, label(ctx.tools.executable(n, key))])),
        defs: ctx.tools.definitions(key).map(d => d.description).sort(),
      }
    }
    const snapView = (key: object) => snap === undefined
      ? null
      : Object.fromEntries(NAMES.map(n => [n, label(snap!.view(key).get(n))]))
    out.push({ error, ...views, snapB: snapView(keyB), snapA: snapView(keyA) })
  }
  await ctx.fiber.dispose()
  return out
}

let text = ''
process.stdin.setEncoding('utf8')
process.stdin.on('data', (chunk: string) => { text += chunk })
process.stdin.on('end', async () => {
  for (const line of text.split('\n')) {
    if (!line.trim()) continue
    const { id, input } = JSON.parse(line) as { id: number, input: { steps: Step[] } }
    try {
      process.stdout.write(JSON.stringify({ id, output: { steps: await runCase(input.steps) } }) + '\n')
    } catch (e) {
      process.stdout.write(JSON.stringify({ id, error: `${(e as Error).name}: ${(e as Error).message}` }) + '\n')
    }
  }
})
