import Creance.Coin
open Creance Blanc
def digit (n : Nat) : Char := "0123456789abcdef".toList[n]!
def hex (b : UInt8) : String := String.ofList [digit (b.toNat / 16), digit (b.toNat % 16)]
def main : IO UInt32 := do
  let fs := entries.map (fun p => p.1.toNat)
  let ok := (fs.zip (fs.drop 1)).all (fun p => p.1 < p.2)
  IO.eprintln s!"functions in order: {ok}"
  unless ok do
    for p in entries do IO.eprintln s!"{p.1.toNat}"
    return 1
  match Prog.compile coin with
  | none => IO.eprintln "the program does not compile"; return 1
  | some bs =>
    IO.eprintln s!"{bs.length} bytes"
    IO.println ("0x" ++ String.join (bs.map hex))
    return 0
