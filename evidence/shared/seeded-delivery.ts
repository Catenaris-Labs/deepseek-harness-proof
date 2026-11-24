import type { Locator, Page, Route } from 'playwright'
import { brandString } from '@deepseek-ai/dsh-brand'
import { createAssistantMessage, createSystemMessage, createUserMessage, type ToolCallId } from '@deepseek-ai/dsh-llm'
import { Session,SESSION_FORMAT_VERSION,type SessionId } from '@deepseek-ai/dsh-session'
import { seedSession, type WebScaffold } from '../scaffold.ts'

export async function seedDelivery(scaffold:WebScaffold,id:string,path:string | string[]) {
  const seed = Session.create(brandString<SessionId>('memory'))
  seed.append('turn/start',{turn:1})
  seed.append('step/start',{turn:1,step:1})
  seed.append('system/message',{turn:1,step:1,message:createSystemMessage('')},{surfaceOp:'append'})
  seed.append('user/message',createUserMessage({content:[{type:'text',text:'Deliver the file.'}],source:{kind:'user'}}),{surfaceOp:'append'})
  seed.append('deliverables/presented',{turn:1,callId:brandString<ToolCallId>('delivery-fixture'),files:(Array.isArray(path) ? path : [path]).map(path => ({path}))})
  seed.append('assistant/message',{turn:1,step:1,stream:[],message:createAssistantMessage({
    content:[{type:'text',text:'FILE_READY'}],source:{provider:'fixture',model:'fixture'}
  })},{surfaceOp:'append'})
  seed.append('step/end',{turn:1,step:1})
  seed.append('turn/end',{turn:1,reason:{kind:'completed'}})
  const header = {type:'session',version:SESSION_FORMAT_VERSION,id:'{{sessionId}}',createdAt:0,cwd:'{{cwd}}',delegationDepth:0,isSeeded:false}
  return seedSession(scaffold,[header,...seed.snapshotEvents()].map(row => JSON.stringify(row)).join('\n')+'\n',id)
}

/** Hold the actual file RPC before dispatch and again after the Host returns.
    Neither checkpoint gives the browser a response to the menu action. */
export async function downloadWithCheckpoints(
  page: Page, action: Locator, sample: () => Promise<void>,
) {
  const match = /\/readBytes(?:\?|$)/u
  let held: Route | undefined
  const captured = Promise.withResolvers<Route>()
  const intercept = (r: Route) => { captured.resolve(r) }
  await page.route(match, intercept, {times: 1})
  try {
    await sample()
    const request = page.waitForRequest(match, {timeout: 12000})
    await action.click()
    await request
    held = await captured.promise
    await sample()
    const reply = await held.fetch()
    try {
      await sample()
      await held.fulfill({response: reply})
      held = undefined
    } finally { await reply.dispose() }
  } finally {
    await held?.abort().catch(() => {})
    await page.unroute(match, intercept)
  }
}
