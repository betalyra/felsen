import FelsenFloat.Prelude

open FloatLib.Floats

private def ofBits (n : Nat) : Binary64 :=
  ExecFloat.Binary.ofNatBits n

private def toBits (x : Binary64) : Nat :=
  ExecFloat.Binary.toNatBits x

private def handleLine (line : String) : String :=
  match line.trimAscii.toString.splitOn " " |>.filter (· != "") with
  | ["add", a, b] =>
    match a.toNat?, b.toNat? with
    | some na, some nb => toString (toBits (ofBits na + ofBits nb))
    | _, _ => "ERR"
  | ["sub", a, b] =>
    match a.toNat?, b.toNat? with
    | some na, some nb => toString (toBits (ofBits na - ofBits nb))
    | _, _ => "ERR"
  | ["mul", a, b] =>
    match a.toNat?, b.toNat? with
    | some na, some nb => toString (toBits (ofBits na * ofBits nb))
    | _, _ => "ERR"
  | ["div", a, b] =>
    match a.toNat?, b.toNat? with
    | some na, some nb => toString (toBits (ofBits na / ofBits nb))
    | _, _ => "ERR"
  | ["min", a, b] =>
    match a.toNat?, b.toNat? with
    | some na, some nb => toString (toBits (FelsenFloat.min (ofBits na) (ofBits nb)))
    | _, _ => "ERR"
  | ["max", a, b] =>
    match a.toNat?, b.toNat? with
    | some na, some nb => toString (toBits (FelsenFloat.max (ofBits na) (ofBits nb)))
    | _, _ => "ERR"
  | ["abs", a] =>
    match a.toNat? with
    | some na => toString (toBits (FelsenFloat.abs (ofBits na)))
    | none => "ERR"
  | ["sqrt", a] =>
    match a.toNat? with
    | some na => toString (toBits (FelsenFloat.sqrt (ofBits na)))
    | none => "ERR"
  | ["isNaN", a] =>
    match a.toNat? with
    | some na => toString (FelsenFloat.isNaN (ofBits na))
    | none => "ERR"
  | ["isFinite", a] =>
    match a.toNat? with
    | some na => toString (FelsenFloat.isFinite (ofBits na))
    | none => "ERR"
  | _ => "ERR"

def main : IO Unit := do
  let stdin ← IO.getStdin
  let content ← stdin.readToEnd
  for line in content.splitOn "\n" do
    if !line.trimAscii.toString.isEmpty then
      IO.println (handleLine line)
