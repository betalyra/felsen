import TsLean

open TsLean

def parseIntList (s : String) : List Int :=
  if s.isEmpty then [] else (s.splitOn ",").filterMap String.toInt?

def runRecordTrace (ops : List String) : String :=
  let (_, outs) := ops.foldl (fun (acc : TsRecord String Int × List String) tok =>
    let (m, log) := acc
    match tok.splitOn ":" with
    | ["set", k, raw] =>
      match raw.toInt? with
      | some v => (Record.set m k v, log)
      | none => (m, log)
    | ["del", k] => (Record.remove m k, log)
    | ["get", k] =>
      let out := match Record.get m k with
        | some v => s!"some:{v}"
        | none => "none"
      (m, log ++ [out])
    | _ => (m, log)) (Record.empty, [])
  String.intercalate "," outs

def evalTsLine (line : String) : String :=
  match line.trimAscii.toString.splitOn "|" with
  | ["divmod", aStr, bStr] =>
    let a := aStr.toInt?.getD 0
    let b := bStr.toInt?.getD 1
    s!"{BigInt.tsDiv a b},{BigInt.tsMod a b}"
  | ["at", xsStr, idxStr] =>
    let xs := parseIntList xsStr
    let idx := idxStr.toInt?.getD 0
    match Array.at_ xs idx with
    | some v => s!"some:{v}"
    | none => "none"
  | ["slice", xsStr, sStr, eStr] =>
    let xs := parseIntList xsStr
    let s := sStr.toInt?.getD 0
    let e := eStr.toInt?.getD 0
    String.intercalate "," ((Array.slice xs s e).map toString)
  | ["record", opsStr] =>
    let ops := if opsStr.isEmpty then [] else opsStr.splitOn ","
    runRecordTrace ops
  | _ => "parse_error"

def main : IO Unit := do
  let stdin ← IO.getStdin
  let content ← stdin.readToEnd
  for line in content.splitOn "\n" do
    let trimmed := line.trimAscii.toString
    if !trimmed.isEmpty then
      IO.println s!"out:{evalTsLine trimmed}"
