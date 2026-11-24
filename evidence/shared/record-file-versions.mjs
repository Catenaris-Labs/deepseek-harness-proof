// Exercise the production GET handler with independently supplied stat and read
// results. This isolates the route contract from filesystem scheduling.
import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { SessionMediaReferences } from '../../upstream/packages/api/session-controller/src/media-references.ts'

const values = ['', 'α', 'β', 'abc'].map(x => Buffer.from(x))
const versions = values.map(x => 'sha256-' + createHash('sha256').update(x).digest('hex'))
for (const [meta, version] of versions.entries()) for (const [body, bytes] of values.entries()) {
  const path = '/fixture/item'
  let media
  const fs = { async resolve() { return {displayPath:path} },
    async stat() { return {type:'file', size:values[meta].length, version} }, async readBytes() { return bytes } }
  SessionMediaReferences.apply({ fs, attachments:{imageLimits:{maxImageBytes:8192}},
    effect: install => install(), connection:{fetch:{register(route) { media = route.fetch; return () => {} }}} })
  for (const [v, token] of [null, 'arbitrary', ...versions].entries()) {
    const url = new URL('http://fixture/api/file')
    url.searchParams.set('path', path)
    if (token !== null) url.searchParams.set('v', token)
    const response = await media(new Request(url))
    let output
    if (response.status === 302) {
      const to = new URL(response.headers.get('location'), url)
      assert.equal(to.searchParams.get('path'), path)
      assert.equal(await response.text(), '')
      output = {redirect:to.searchParams.get('v')}
    } else {
      assert.equal(response.status, 200)
      output = {ok:[...new Uint8Array(await response.arrayBuffer())]}
    }
    console.log(JSON.stringify({input:[meta,body,v], output}))
  }
}
