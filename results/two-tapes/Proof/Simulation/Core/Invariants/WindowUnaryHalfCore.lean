module

public import WindowUnaryConsumedCore

@[expose] public section

namespace TwoTapes.Physical.Preparation

/-- App. A, Initialize a frame: halve a unary copy of s on disjoint
scratch. Keep the second live token of each pair, ignoring inactive
gaps, so no compaction, unleased endpoint or third tape is needed.
The original caller token and first/last flags are never changed. -/
def unaryHalfScanMode (odd kept : Bool) : Fin 9 :=
  if kept then (if odd then 3 else 2) else (if odd then 1 else 0)

def unaryHalfRewindMode (kept : Bool) : Fin 9 := if kept then 5 else 4
def unaryHalfDoneMode (kept : Bool) : Fin 9 := if kept then 7 else 6

def unaryHalfTable {a b pa pb : Nat} (U : UnaryCountCodec a b pa pb) : Table 9 a b :=
  fun q x y =>
    let head := U.keepB y
    if q.val<4 then
      if U.token head=true then
        let odd := decide (q.val%2=1)
        let saw := decide (2≤q.val)
        let live := U.consumed y
        let keep := live && odd
        let nextOdd := if live then !odd else odd
        let nextSaw := saw || keep
        let write := U.putCount y keep
        if U.last head=true then
          ⟨unaryHalfRewindMode nextSaw,x,write,.stay,.stay⟩
        else ⟨unaryHalfScanMode nextOdd nextSaw,x,write,.stay,.right⟩
      else ⟨8,x,y,.stay,.stay⟩
    else if q=4 ∨ q=5 then
      if U.token head=true then
        if U.first head=true then
          ⟨unaryHalfDoneMode (decide (q=5)),x,y,.stay,.stay⟩
        else ⟨q,x,y,.stay,.left⟩
      else ⟨8,x,y,.stay,.stay⟩
    else ⟨q,x,y,.stay,.stay⟩

def unaryLiveCount (live : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => unaryLiveCount live i+(if live i then 1 else 0)

def unaryHalfKept (live : Nat → Bool) (i : Nat) : Bool :=
  live i && decide (unaryLiveCount live i%2=1)

def unaryHalfOldLive {a b pa pb : Nat} (U : UnaryCountCodec a b pa pb)
    (cells : Int → Fin b) (B : Int) : Nat → Bool :=
  fun i => U.consumed (cells (unaryCountAddress B i))

end TwoTapes.Physical.Preparation
