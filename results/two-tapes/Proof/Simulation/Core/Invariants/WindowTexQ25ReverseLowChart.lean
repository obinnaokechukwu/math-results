module
public import WindowUnaryBFieldFromReverseTraceCut

@[expose] public section
namespace TwoTapes.Physical.Preparation

theorem q25ReverseLowChart (low : Fin a → Bool) (word : Int → Fin a)
    (base head : Int) (m : Nat) (positive : 0 < m)
    (high : head = base + Int.ofNat (m-1))
    (chart : ∀ j : Nat, j < m → low (word (base + Int.ofNat j)) = decide (j=0)) :
    ∀ i : Nat, i < m → low (word (head - Int.ofNat i)) = decide (i+1=m) := by
  intro i hi
  have usable : i ≤ m-1 := by omega
  have jlt : m-1-i < m := by omega
  have loc : head - Int.ofNat i = base + Int.ofNat (m-1-i) := by
    rw [high]
    change base + ((m-1 : Nat) : Int) - (i : Int) = base + ((m-1-i : Nat) : Int)
    rw [Int.natCast_sub usable]
    omega
  rw [loc, chart _ jlt]
  by_cases endOfFrame : i+1=m
  · have zero : m-1-i=0 := by omega
    simp [zero,endOfFrame]
  · have nonzero : m-1-i≠0 := by omega
    simp [nonzero,endOfFrame]

end TwoTapes.Physical.Preparation
