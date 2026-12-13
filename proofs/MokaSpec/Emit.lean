namespace MokaSpec.Emit

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def escapeByte (b : UInt8) : String :=
  let n := b.toNat
  if n == 34 then "\\\""
  else if n == 92 then "\\\\"
  else if 32 ≤ n ∧ n < 127 then String.singleton (Char.ofNat n)
  else "\\x" ++ String.singleton (hexDigit (n / 16)) ++ String.singleton (hexDigit (n % 16))

def bytesOf (s : String) : List UInt8 := s.toUTF8.toList

def c3Bytes (bytes : List UInt8) : String := "\"" ++ String.join (bytes.map escapeByte) ++ "\""

def c3Text (s : String) : String := c3Bytes (bytesOf s)

def c3Bool (b : Bool) : String := if b then "true" else "false"

def c3Long (i : Int) : String :=
  if i == -9223372036854775808 then "(-9223372036854775807L - 1)" else toString i ++ "L"

end MokaSpec.Emit
