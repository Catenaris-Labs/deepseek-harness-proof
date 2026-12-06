// Translate the projected function bodies independently of LemmaScript's backend.
const fs = require("node:fs");
const path = require("node:path");
const [compiler, work] = process.argv.slice(2);
const {ts, parse} = require("../lemmascript-catalog/source.cjs")(compiler);
const tree = parse(fs.readFileSync(path.join(work,"PermissionProgram.ts"),"utf8"));
const lines = ["import PermissionIR", "import MethodRefinements", "namespace PermissionEntry.Projected", "open IR HarnessSecurity",
  "attribute [local simp] run Stmt.eval Expr.eval List.lookup"];
const q = JSON.stringify;
function reject(node) { throw Error("Unsupported permission projection: " + node.getText()); }
function typeOf(node) {
  if (node?.kind === ts.SyntaxKind.BooleanKeyword) return "flag";
  if (node?.kind === ts.SyntaxKind.StringKeyword) return "text";
  throw Error("Expected a Boolean or string annotation");
}
function lower(fun) {
  if (!ts.isFunctionDeclaration(fun) || !fun.name || !fun.body || fun.modifiers || fun.asteriskToken || fun.typeParameters) reject(fun);
  const name = "«" + fun.name.text + "»", returnType = typeOf(fun.type);
  const env = new Map(), parameters = new Map(), binders = [], inputs = [], cases = [], args = [];
  for (const param of fun.parameters) {
    if (!ts.isIdentifier(param.name) || param.initializer || param.questionToken || param.dotDotDotToken) reject(param);
    const type = typeOf(param.type), key = param.name.text, arg = "x" + args.length;
    if (env.has(key)) reject(param);
    env.set(key,type);
    parameters.set(key,arg);
    args.push(arg);
    binders.push("(" + arg + " : " + (type === "flag" ? "Bool" : "String") + ")");
    inputs.push("(" + q(key) + ",." + type + " " + arg + ")");
    if (type === "flag") cases.push("cases " + arg);
  }
  const expr = (node, scope) => {
    if (ts.isParenthesizedExpression(node)) return expr(node.expression,scope);
    if (ts.isIdentifier(node) && scope.has(node.text)) return [scope.get(node.text),"(.variable " + q(node.text) + ")"];
    if (ts.isStringLiteral(node)) return ["text","(.literal (.text " + q(node.text) + "))"];
    if (node.kind === ts.SyntaxKind.TrueKeyword || node.kind === ts.SyntaxKind.FalseKeyword)
      return ["flag","(.literal (.flag " + node.getText() + "))"];
    if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.ExclamationToken) {
      const [t,e] = expr(node.operand,scope);
      if (t !== "flag") reject(node);
      return ["flag","(.neg " + e + ")"];
    }
    if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.EqualsEqualsEqualsToken) {
      const [t,a] = expr(node.left,scope), [u,b] = expr(node.right,scope);
      if (t !== u) reject(node);
      if (t === "text" && ts.isIdentifier(node.left) && parameters.has(node.left.text) && ts.isStringLiteral(node.right)) {
        cases.push("by_cases h" + cases.length + " : " + parameters.get(node.left.text) + " = " + q(node.right.text));
      }
      return ["flag","(.strictEq " + a + " " + b + ")"];
    }
    if (ts.isConditionalExpression(node)) {
      const [test,c] = expr(node.condition,scope);
      const [yes,a] = expr(node.whenTrue,scope), [no,b] = expr(node.whenFalse,scope);
      if (test !== "flag" || yes !== no) reject(node);
      return [yes,"(.choose " + c + " " + a + " " + b + ")"];
    }
    return reject(node);
  };
  const stmt = (node,scope) => {
    if (ts.isBlock(node)) {
      const local = new Map(scope), body = node.statements.map(s => stmt(s,local));
      return "(.block " + body.reduceRight((next,s) => "(.seq " + s + " " + next + ")",".skip") + ")";
    }
    if (ts.isReturnStatement(node) && node.expression) {
      const [type,v] = expr(node.expression,scope);
      if (type !== returnType) reject(node);
      return "(.ret " + v + ")";
    }
    if (ts.isVariableStatement(node) && (node.declarationList.flags & ts.NodeFlags.Const) !== 0) {
      const ds = node.declarationList.declarations;
      if (ds.length !== 1 || !ts.isIdentifier(ds[0].name) || !ds[0].initializer) reject(node);
      const [type,v] = expr(ds[0].initializer,scope), key = ds[0].name.text;
      if (scope.has(key) || (ds[0].type && typeOf(ds[0].type) !== type)) reject(node);
      scope.set(key,type);
      return "(.declare " + q(key) + " " + v + ")";
    }
    if (ts.isIfStatement(node)) {
      const [type,test] = expr(node.expression,scope);
      if (type !== "flag") reject(node);
      const yes = stmt(node.thenStatement,new Map(scope));
      const no = node.elseStatement ? stmt(node.elseStatement,new Map(scope)) : ".skip";
      return "(.branch " + test + " " + yes + " " + no + ")";
    }
    return reject(node);
  };
  const body = "«" + fun.name.text + "Body»";
  lines.push("def " + body + " : Stmt := " + stmt(fun.body,env));
  lines.push("attribute [local simp] " + body + " Pure." + name);
  lines.push("set_option maxHeartbeats 1000000 in\ntheorem " + [name,...binders,":"].join(" ") +
    "\n    run " + body + " [" + inputs.join(",") + "] = (" + ["_root_." + name,...args].join(" ") + ").map Value." + returnType + " := by" +
    "\n  rw [MethodRefinements." + name + "]" +
    "\n  " + [...cases,"simp_all"].join(" <;> "));
  const evalName = "«eval_" + fun.name.text + "»";
  const accessor = returnType === "flag" ? "Value.asFlag" : "Value.asText";
  const method = ["_root_." + name,...args].join(" ");
  lines.push("def " + [evalName,...binders,":="].join(" ") + "\n  (run " + body + " [" +
    inputs.join(",") + "]).bind " + accessor);
  lines.push("@[simp] theorem «" + fun.name.text + "_eval_eq» " + [...binders,":"].join(" ") +
    "\n    " + [evalName,...args].join(" ") + " = " + method + " := by rw [" + evalName + ", " + name + "]; simp");
}
if (tree.parseDiagnostics.length || !tree.statements.length) throw Error("Invalid or empty permission projection");
for (const fun of tree.statements) lower(fun);
lines.push("end PermissionEntry.Projected");
fs.writeFileSync(path.join(work,"PermissionIRProofs.lean"),lines.join("\n\n") + "\n");
