-- Prints Lean's own answers for level questions, one line per input line.
-- Input: lines of two levels in prefix form separated by " | ".
--   z = zero, s L = succ, m L L = max, i L L = imax, pNAME = param
import Lean
open Lean

partial def parse (toks : Array String) (i : Nat) : Level × Nat :=
  let t := toks[i]!
  if t == "z" then (.zero, i+1)
  else if t == "s" then
    let (a, j) := parse toks (i+1)
    (.succ a, j)
  else if t == "m" then
    let (a, j) := parse toks (i+1)
    let (b, k) := parse toks j
    (.max a b, k)
  else if t == "i" then
    let (a, j) := parse toks (i+1)
    let (b, k) := parse toks j
    (.imax a b, k)
  else
    let rest := String.ofList (t.toList.drop 1)
    let n := (rest.splitOn ".").foldl (fun (n : Name) (c : String) =>
      match c.toNat? with
      | some k => Name.num n k
      | none => Name.str n c) Name.anonymous
    (.param n, i+1)

partial def show1 : Level → String
  | .zero => "z"
  | .succ a => "s " ++ show1 a
  | .max a b => "m " ++ show1 a ++ " " ++ show1 b
  | .imax a b => "i " ++ show1 a ++ " " ++ show1 b
  | .param n => "p" ++ n.toString (escape := false)
  | .mvar _ => "?"

def main (args : List String) : IO Unit := do
  let lines ← IO.FS.lines args[0]!
  let out ← IO.getStdout
  for line in lines do
    match line.splitOn " | " with
    | [a, b] =>
      let ta := (a.splitOn " ").toArray
      let tb := (b.splitOn " ").toArray
      let (u, _) := parse ta 0
      let (v, _) := parse tb 0
      let e := if Level.isEquiv u v then "1" else "0"
      let g := if Level.geq u v then "1" else "0"
      out.putStrLn s!"{e} {g} {show1 u.normalize} | {show1 v.normalize}"
    | _ => pure ()
