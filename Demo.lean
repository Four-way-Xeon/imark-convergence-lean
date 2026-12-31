import IMark

/-! Run with `lake env lean --run Demo.lean [heap]`. -/

open IMark

private def play (m : Nat) : IO Unit := do
  IO.println s!"石堆 {m}，可减 1、减 2，或整除 2、3。"
  IO.println s!"Grundy 分值为 {Pair.value m}。"
  match Pair.reply m with
  | none => IO.println "双方都走得最好时，先手必败。"
  | some q => IO.println s!"先手可以走到 {q}，把零分局面留给对方。"

private def example235 : IO Unit := do
  IO.println "每步减 1，或整除 2、3、5。从 28066 开始猜分值。"
  let n := 28066
  let a := table 1 [2, 3, 5] (n + 13)
  let mut x := 0
  let mut y := 1
  IO.println "偏移    堆数    猜 0    猜 1    真值"
  for i in [:13] do
    let m := n + i
    if i > 0 then
      let others := (divisions [2, 3, 5] m).map (fun q => a[q]?.getD 0)
      x := mex (x :: others)
      y := mex (y :: others)
    let pad := if i < 10 then " " else ""
    IO.println s!"{pad}{i}      {m}     {x}       {y}       {a[m]?.getD 0}"
  unless x == 0 && y == 0 do throw (IO.userError "Unexpected trace")

private def fast235 (m : Nat) : IO Unit := do
  let c := Fast.cache 1 [2, 3, 5] 12 m
  IO.println s!"石堆 {m}，可减 1，或整除 2、3、5。"
  IO.println s!"Grundy 分值为 {c.getD m 0}，缓存了 {c.size} 个石堆的结果。"

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    example235
    IO.println ""
    play (10^30 + 2)
  | ["235", x] =>
    match x.toNat? with
    | some m => fast235 m
    | none =>
      IO.eprintln "请输入一个非负整数。"
      return 1
  | [x] =>
    match x.toNat? with
    | some m => play m
    | none =>
      IO.eprintln "请输入一个非负整数。"
      return 1
  | _ =>
    IO.eprintln "用法  lake env lean --run Demo.lean [235] 28066"
    return 1
  return 0
