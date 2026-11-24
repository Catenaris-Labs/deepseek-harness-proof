// Compile against the published hook context. Both checks fail if either
// field becomes writable. They make no assumption about JavaScript callers.
import type { ToolDispatchExecution, ToolRunContext } from '../../../upstream/packages/core/tools/lib/types/index.js'

type Equal<A, B> =
  (<T>() => T extends A ? 1 : 2) extends (<T>() => T extends B ? 1 : 2) ? true : false
type Check<T extends true> = T
type IsReadOnly<T, K extends keyof T> = Equal<Pick<T, K>, Readonly<Pick<T, K>>>
export type BodyParent = Check<IsReadOnly<ToolRunContext, 'parent'>>
export type BodyRoot = Check<IsReadOnly<ToolRunContext, 'rootCallId'>>
export type WrapperParent = Check<IsReadOnly<ToolDispatchExecution, 'parent'>>
export type WrapperRoot = Check<IsReadOnly<ToolDispatchExecution, 'rootCallId'>>
