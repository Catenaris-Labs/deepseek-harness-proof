// This frontend consumes projected TypeScript bodies. It does not read the Lean backend's output.
const fs = require("node:fs");
const path = require("node:path");
const [compiler, output, ...inputs] = process.argv.slice(2);
const { ts, parse, projectedType, leanType } = require("./source.cjs")(compiler);
const quoted = (name) => "«" + name + "»";
function expect(actual, expected, where) {
  if (actual !== expected) throw Error(where + ": expected " + expected + ", got " + actual);
}
function term(type, op, ...xs) {
  return { type, code: "(." + op + (xs.length ? " " + xs.join(" ") : "") + ")" };
}
function literal(type, value) {
  if (typeof value === "string" && /[\uD800-\uDFFF]/u.test(value))
    throw Error("Unpaired UTF-16 surrogate in projection");
  return term(type, "value", "(" + JSON.stringify(value) + " : " + leanType(type) + ")");
}
function arrayElement(t) {
  if (!t.endsWith("[]")) throw Error("Expected an array, got " + t);
  return t.slice(0, -2);
}

function translate(fun, sig, known) {
  const name = fun.name.text,
    called = new Set(),
    env = new Map();
  const unseen = new Set();
  function inventory(n) {
    if (ts.isStatement(n)) unseen.add(n);
    ts.forEachChild(n, inventory);
  }
  fun.body.statements.forEach(inventory);
  let nextLocal = 0;
  const fresh = () => "v" + nextLocal++;
  function fail(n) {
    throw Error(name + ": unsupported syntax: " + n.getText());
  }
  const params = fun.parameters.map((param, i) => {
    if (
      !ts.isIdentifier(param.name) ||
      param.questionToken ||
      param.dotDotDotToken ||
      param.initializer ||
      env.has(param.name.text)
    )
      fail(param);
    const v = { type: sig.args[i], code: "_x" + i };
    env.set(param.name.text, v);
    return v;
  });

  function expr(n, scope, hint) {
    const child = (x) => expr(x, scope);
    if (ts.isParenthesizedExpression(n)) return expr(n.expression, scope, hint);
    if (ts.isIdentifier(n) && scope.has(n.text)) return scope.get(n.text);
    if (ts.isStringLiteral(n) || ts.isNoSubstitutionTemplateLiteral(n)) return literal("string", n.text);
    if (ts.isNumericLiteral(n) && Number.isSafeInteger(Number(n.text))) return literal("number", Number(n.text));
    if (n.kind === ts.SyntaxKind.TrueKeyword || n.kind === ts.SyntaxKind.FalseKeyword)
      return literal("boolean", n.kind === ts.SyntaxKind.TrueKeyword);
    if (ts.isPrefixUnaryExpression(n)) {
      const v = child(n.operand);
      if (n.operator === ts.SyntaxKind.ExclamationToken && v.type === "boolean")
        return term(v.type, "neg", v.code);
      if (n.operator === ts.SyntaxKind.MinusToken && v.type === "number")
        return term(v.type, "sub", literal("number", 0).code, v.code);
      fail(n);
    }
    if (ts.isBinaryExpression(n)) {
      const a = child(n.left),
        b = child(n.right),
        op = n.operatorToken.getText();
      expect(a.type, b.type, n.getText());
      if (op === "===" || op === "!==") {
        if (a.type.endsWith("[]")) fail(n); // Array identity is not structural equality.
        const eq = term("boolean", "eqv", a.code, b.code);
        return op === "===" ? eq : term("boolean", "neg", eq.code);
      }
      if (a.type === "boolean" && ["&&", "||"].includes(op))
        return term(a.type, op === "&&" ? "both" : "either", a.code, b.code);
      if (a.type === "string" && op === "+") return term(a.type, "cat", a.code, b.code);
      const arithmetic = { "+": "add", "-": "sub", "*": "mul", "%": "rem" };
      if (a.type === "number" && Object.hasOwn(arithmetic, op)) {
        // The sole projected remainder uses a positive literal divisor.
        if (op === "%" && !(ts.isNumericLiteral(n.right) && Number(n.right.text) > 0)) fail(n);
        return term(a.type, arithmetic[op], a.code, b.code);
      }
      if (a.type === "number" && ["<", "<=", ">", ">="].includes(op)) {
        const reverse = op.startsWith(">");
        return term(
          "boolean",
          op.length === 1 ? "lt" : "le",
          reverse ? b.code : a.code,
          reverse ? a.code : b.code,
        );
      }
      fail(n);
    }
    if (ts.isConditionalExpression(n)) {
      const test = child(n.condition),
        a = expr(n.whenTrue, scope, hint),
        b = expr(n.whenFalse, scope, a.type);
      expect(test.type, "boolean", name);
      expect(a.type, b.type, name);
      return term(a.type, "choose", test.code, a.code, b.code);
    }
    if (ts.isArrayLiteralExpression(n)) {
      const values = n.elements.map(child);
      const element = values.length ? values[0].type : arrayElement(hint ?? "");
      let result = term(element + "[]", "empty");
      for (const v of values) {
        expect(v.type, element, name);
        result = term(result.type, "push", result.code, v.code);
      }
      return result;
    }
    if (ts.isPropertyAccessExpression(n) && n.name.text === "length" && !n.questionDotToken) {
      const v = child(n.expression);
      expect(v.type, "string", name);
      return term("number", "units", v.code);
    }
    if (ts.isTemplateExpression(n)) {
      let text = literal("string", n.head.text);
      for (const s of n.templateSpans) {
        const v = child(s.expression);
        expect(v.type, "string", name);
        text = term(
          "string",
          "cat",
          term("string", "cat", text.code, v.code).code,
          literal("string", s.literal.text).code,
        );
      }
      return text;
    }
    if (ts.isCallExpression(n) && !n.questionDotToken && !n.typeArguments) {
      const f = n.expression;
      if (ts.isIdentifier(f) && !scope.has(f.text) && known.has(f.text)) {
        const callee = known.get(f.text);
        expect(n.arguments.length, callee.args.length, name);
        const args = n.arguments.map((x, i) => {
          const a = expr(x, scope, callee.args[i]);
          expect(a.type, callee.args[i], name);
          return a.code;
        });
        called.add(f.text);
        const locals = args.map(fresh);
        let result = {
          type: callee.ret,
          code: "(" + [quoted(f.text), ...locals.map((v) => "(.value " + v + ")")].join(" ") + ")",
        };
        for (let i = args.length - 1; i >= 0; i--)
          result = term(callee.ret, "bindValue", args[i], "(fun " + locals[i] + " => " + result.code + ")");
        return result;
      }
      if (ts.isPropertyAccessExpression(f) && !f.questionDotToken && n.arguments.length === 1) {
        const xs = child(f.expression),
          element = arrayElement(xs.type),
          arg = n.arguments[0];
        if (f.name.text === "includes" && !element.endsWith("[]")) {
          const v = child(arg);
          expect(v.type, element, name);
          return term("boolean", "includes", xs.code, v.code);
        }
        if (["every", "some", "filter"].includes(f.name.text) && ts.isArrowFunction(arg) && arg.parameters.length === 1) {
          const p = arg.parameters[0];
          if (!ts.isIdentifier(p.name) || p.initializer || p.dotDotDotToken || p.questionToken || arg.modifiers)
            fail(n);
          const local = new Map(scope),
            binder = "item" + scope.size;
          local.set(p.name.text, term(element, "value", binder));
          const test = expr(arg.body, local);
          expect(test.type, "boolean", name);
          return term(
            f.name.text === "filter" ? xs.type : "boolean",
            f.name.text === "some" ? "any" : f.name.text,
            xs.code,
            "(fun " + binder + " => " + test.code + ")",
          );
        }
      }
    }
    fail(n);
  }

  // A continuation represents lexical fall-through. A return discards it.
  function sequence(stmts, scope, next) {
    if (!stmts.length) return next();
    const [s, ...rest] = stmts;
    unseen.delete(s);
    const later = () => sequence(rest, scope, next);
    if (ts.isReturnStatement(s) && s.expression) {
      const v = expr(s.expression, scope, sig.ret);
      expect(v.type, sig.ret, name);
      return v;
    }
    if (ts.isBlock(s)) return sequence([...s.statements], new Map(scope), later);
    if (ts.isIfStatement(s)) {
      const test = expr(s.expression, scope);
      expect(test.type, "boolean", name);
      const yes = sequence([s.thenStatement], new Map(scope), later);
      const no = s.elseStatement ? sequence([s.elseStatement], new Map(scope), later) : later();
      return term(sig.ret, "choose", test.code, yes.code, no.code);
    }
    if (ts.isVariableStatement(s) && (s.declarationList.flags & ts.NodeFlags.Const) !== 0) {
      const ds = s.declarationList.declarations;
      if (
        ds.length !== 1 ||
        !ts.isIdentifier(ds[0].name) ||
        !ds[0].initializer ||
        scope.has(ds[0].name.text) ||
        known.has(ds[0].name.text)
      )
        fail(s);
      const v = expr(ds[0].initializer, scope);
      if (ds[0].type) expect(v.type, projectedType(ds[0].type), name);
      const local = fresh(),
        extended = new Map(scope);
      extended.set(ds[0].name.text, term(v.type, "value", local));
      const tail = sequence(rest, extended, next);
      return term(tail.type, "bindValue", v.code, "(fun " + local + " => " + tail.code + ")");
    }
    fail(s);
  }
  const body = sequence([...fun.body.statements], env, () => {
    throw Error(name + ": missing return");
  });
  if (unseen.size) throw Error(name + ": unsupported or unreachable statement: " + [...unseen][0].getText());
  const binders = params.map((p) => "(" + p.code + " : Expr " + leanType(p.type) + ")").join(" ");
  const app = [quoted(name), ...params.map((p) => p.code)].join(" ");
  const pure = ["_root_.Pure." + quoted(name), ...params.map((p) => p.code + ".eval")].join(" ");
  const unfold = [
    quoted(name),
    ...Array.from(called, (s) => quoted(s + "_correct")),
    "_root_.Pure." + quoted(name),
  ].join(" ");
  const values = params.map((p) => "(" + p.code + " : " + leanType(p.type) + ")").join(" ");
  const applied = [quoted(name), ...params.map((p) => "(.value " + p.code + ")")].join(" ");
  const method = ["_root_." + quoted(name), ...params.map((p) => p.code)].join(" ");
  // Normalize associative string concatenation before definitional equality
  // expands the implementation of long UTF-8 literals.
  const proof = body.code.startsWith("(.cat ")
    ? "  projection_cat_eq unfold " + quoted(name) + " _root_.Pure." + quoted(name)
    : "  projection_eq";
  return `def ${quoted(name)} ${binders} : Expr ${leanType(sig.ret)} :=
  ${body.code}

section
attribute [local simp] ${unfold}
set_option maxHeartbeats 1500000 in
theorem ${quoted(name + "_correct")} ${binders} : (${app}).eval = ${pure} := by
${proof}
end

theorem ${quoted(name + "_checked")} ${values} : (${applied}).checked = ${method} ↔ (${applied}).admissible = true := by
  rw [MethodRefinements.${quoted(name)}, checked_iff, ${quoted(name + "_correct")}]
  exact and_iff_left rfl
`;
}

const defs = [],
  imports = [];
for (const file of inputs) {
  const tree = parse(fs.readFileSync(file, "utf8")),
    known = new Map();
  if (tree.parseDiagnostics.length || !tree.statements.length) throw Error("Invalid or empty file: " + file);
  imports.push("import «" + path.basename(file, ".ts") + ".types»");
  for (const f of tree.statements) {
    if (!ts.isFunctionDeclaration(f) || !f.name || !f.body || f.modifiers || f.asteriskToken || f.typeParameters)
      throw Error("Unexpected declaration in " + file);
    const sig = { args: f.parameters.map((p) => projectedType(p.type)), ret: projectedType(f.type) };
    defs.push(translate(f, sig, known));
    known.set(f.name.text, sig);
  }
}
if (!defs.length) throw Error("No functions to compare");
fs.writeFileSync(
  output,
  [
    "import ProjectionExpr",
    "import MethodRefinements",
    ...imports,
    "",
    "namespace HarnessSecurity.ProjectedBodies",
    "open Projection",
    "attribute [local simp] Expr.eval choose_cond decide_eq_true_eq decide_eq_false_iff_not ite_not String.append_assoc",
    ...defs,
    "end HarnessSecurity.ProjectedBodies",
    "",
  ].join("\n\n"),
);
console.log(defs.length + " AST body obligations from " + inputs.length + " projections");
