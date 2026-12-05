const assert = require("node:assert/strict");

module.exports = function extractFinalArguments({pi,ts,decl,only}) {
  const json = pi("ai/src/utils/json-parse.ts");
  const args = pi("ai/src/utils/streaming-json.ts");
  const parser = decl(json,"parseToolCallArguments");
  const loop = pi("agent/src/agent-loop.ts");
  const responses = decl(pi("ai/src/api/openai-responses-shared.ts"),"processResponsesStream");
  const validate = decl(pi("ai/src/utils/validation.ts"),"validateToolArguments");
  function has(node,...parts) {
    const source = node.getText().replace(/\s+/g,"");
    for (const part of parts) assert.ok(source.includes(part),part);
  }
  const stream = only(args,n=>ts.isClassDeclaration(n)&&n.name?.text==="ToolCallArgumentsStream");
  has(decl(stream,"append"),"this.#text+=delta","this.#parser.append(delta)");
  has(decl(stream,"replace"),"text.startsWith(this.#text)","text.slice(this.#text.length)",
    "this.#text=\"\";this.#parser=newStreamingJsonParser()","this.append(text)");
  has(decl(stream,"finish"),"returnparseToolCallArguments(this.#text)");
  has(responses,"item.arguments?args.append(item.arguments):{}","slot.input.arguments.append(event.delta)",
    "slot.input.arguments.replace(event.arguments)","if(item.arguments)slot.input.arguments.replace(item.arguments)",
    "Object.assign(slot.block,slot.input.arguments.finish())");
  has(decl(responses,"getSlot"),"outputSlots.get(outputIndex)","slot?.type===type");
  for(const kind of ["response.function_call_arguments.delta","response.function_call_arguments.done"]){
    const branch=only(responses,n=>ts.isIfStatement(n)&&n.expression.getText()==='event.type === "'+kind+'"').thenStatement;
    has(branch,'getSlot(event.output_index,"toolCall")','if(slot?.input.kind!=="json")continue');
  }
  has(decl(responses,"getOrCreateSlot"),"outputSlots.get(outputIndex)??createSlot(outputIndex,item)");
  has(decl(json,"repairJson"),"if(!inString)","/^[0-9a-fA-F]{4}$/.test(unicodeDigits)","index+=5",
    "VALID_JSON_ESCAPES.has(nextChar)","index+=1","escapeControlCharacter(char)");
  has(decl(json,"parseJsonWithRepair"),"returnJSON.parse(json)","if(repairedJson!==json)","returnJSON.parse(repairedJson)");
  has(parser,"if(!json?.trim())return{arguments:{}}","typeofparsed!==\"object\"||parsed===null||Array.isArray(parsed)");
  has(decl(loop,"prepareToolCallArguments"),"...toolCall,arguments:preparedArguments");
  has(validate,"if(toolCall.argumentsError)","getValidator(tool.parameters).parse(structuredClone(toolCall.arguments))",
    "if(result.ok){returnresult.value;}");
  has(decl(loop,"prepareToolCall"),"validateToolArguments(tool,preparedToolCall)","args:validatedArgs");
  has(decl(loop,"executePreparedToolCall"),"prepared.tool.execute(prepared.toolCall.id,prepared.argsasnever");

  const escapes = decl(json,"VALID_JSON_ESCAPES").initializer.arguments[0].elements.map(x=>x.text.charCodeAt(0));
  const control = only(decl(json,"escapeControlCharacter"),ts.isSwitchStatement);
  const shortEscapes = control.caseBlock.clauses.filter(ts.isCaseClause).map(c=>
    "if (unit === "+c.expression.text.charCodeAt(0)+") return "+JSON.stringify(c.statements[0].expression.text)+";");
  const badType = only(parser,ts.isThrowStatement).expression.arguments[0].text;
  const diagnostic = only(parser,n=>ts.isPropertyAssignment(n)&&n.name.getText()==="argumentsError").initializer;
  assert.deepEqual(diagnostic.templateSpans.map(x=>x.expression.getText()),["error instanceof Error ? error.message : String(error)","json"]);
  const scan=only(decl(json,"repairJson"),ts.isForStatement).statement.statements;
  const outside=scan[1],quote=scan[2],slash=scan[3];
  assert.equal(outside.expression.getText(),"!inString");
  assert.equal(quote.expression.left.getText(),"char");
  assert.equal(quote.expression.right.text.charCodeAt(0),34);
  assert.equal(slash.expression.left.getText(),"char");
  assert.equal(slash.expression.right.text.charCodeAt(0),92);
  const slashTests=slash.thenStatement.statements.filter(ts.isIfStatement).map(n=>n.expression.getText());
  assert.deepEqual(slashTests,["nextChar === undefined",'nextChar === "u"',"VALID_JSON_ESCAPES.has(nextChar)"]);
  const scanner = "function piArgRepairStep(inString: boolean,unit: number,unicode: boolean,simple: boolean,control: boolean): number { "+
    "if ("+outside.expression.getText()+") return 0; if (unit === "+quote.expression.right.text.charCodeAt(0)+") return 1; "+
    "if (unit === "+slash.expression.right.text.charCodeAt(0)+") return unicode ? 2 : simple ? 3 : 4; return control ? 5 : 6; }";
  return [scanner,
    "function piArgSimpleEscape(unit: number): boolean { return "+escapes.map(x=>"unit === "+x).join(" || ")+"; }",
    "function piArgShortEscape(unit: number): string { "+shortEscapes.join(" ")+' return ""; }',
    "function piArgNonObject(): string { return "+JSON.stringify(badType)+"; }",
    "function piArgSeparator(): string { return "+JSON.stringify(diagnostic.templateSpans[0].literal.text)+"; }"
  ].join("\n")+"\n";
};
