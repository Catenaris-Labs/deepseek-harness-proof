namespace HarnessSecurity.JsText

-- ECMAScript WhiteSpace and LineTerminator, as used by String.prototype.trim.
def whitespace (c : Char) : Bool :=
  let n := c.toNat
  [9,10,11,12,13,32,160,5760,8232,8233,8239,8287,12288,65279].contains n ||
    (8192 ≤ n && n ≤ 8202)

def trim (s : String) : String :=
  String.ofList (((s.toList.dropWhile whitespace).reverse.dropWhile whitespace).reverse)

end HarnessSecurity.JsText
