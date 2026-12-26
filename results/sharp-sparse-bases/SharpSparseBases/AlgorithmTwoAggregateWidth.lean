module
public import SharpSparseBases.AlgorithmTwoRational
public import SharpSparseBases.AlgorithmTwoFactorShape
import Mathlib.Tactic

/-! # Aggregate numerator and comparison word fitting for h=2.
Integer coefficient sums retain the shared source normalization rather
than accumulating independent factorial denominators. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
variable {N R r : ℕ} {Z : Fin 0→Type}

theorem actualTwoRows_length (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) :
    (actualTwoRows T).length=r*R := by
  unfold actualTwoRows
  simp [List.length_flatten,List.map_ofFn,Function.comp_def]

theorem actualTwoPairs_length (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) :
    (actualTwoPairs T).length=r*R*R := by
  unfold actualTwoPairs
  simp [List.length_flatten,List.map_ofFn,Function.comp_def,Nat.mul_assoc]

private theorem nat_list_sum_bound {A : Type} (xs : List A) (g : A→ℕ) (W : ℕ)
    (h : ∀ x∈xs,g x≤2^W) : (xs.map g).sum≤2^(W+xs.length) := by
  have hsum := List.sum_le_sum (l:=xs) (f:=g) (g:=fun _=>2^W) h
  have hsum' : (xs.map g).sum≤xs.length*2^W := by simpa [List.sum_replicate,mul_comm] using hsum
  exact hsum'.trans (by rw [pow_add]; simpa [mul_comm] using Nat.mul_le_mul_right (2^W) (Nat.lt_two_pow_self.le : xs.length≤2^xs.length))

theorem twoJCount_bound (rows : List (Fin N→ColumnKind)) (l k B : ℕ) (f : Fin N→ℕ)
    (hf : ∀ j,f j+l≤B) :
    twoJCount rows l k f≤2^(htwoCoefficientWidth N B+rows.length) := by
  unfold twoJCount
  apply nat_list_sum_bound
  intro x _
  exact (htwo_firstDP_word l k N B f x hf _ (by simp [BoundedDegree])).le

theorem twoKCount_bound (pairs : List ((Fin N→ColumnKind)×(Fin N→ColumnKind))) (l k B : ℕ) (f : Fin N→ℕ)
    (hf : ∀ j,f j+l≤B) :
    twoKCount pairs l k f≤2^(htwoCoefficientWidth N B+pairs.length) := by
  unfold twoKCount
  apply nat_list_sum_bound
  intro xy _
  exact (htwo_pairDP_word l k N B f xy.1 xy.2 hf _ (by simp [BoundedDegree])).le

def htwoAggregateWidth (N B R r : ℕ) : ℕ := htwoCoefficientWidth N B+r*R+r*R*R

theorem actualTwoCounts_bound (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (l k B : ℕ) (f : Fin N→ℕ)
    (hf : ∀ j,f j+l≤B) :
    twoJCount (actualTwoRows T) l k f≤2^(htwoAggregateWidth N B R r) ∧
    twoKCount (actualTwoPairs T) l k f≤2^(htwoAggregateWidth N B R r) := by
  have hJ := twoJCount_bound (actualTwoRows T) l k B f hf
  have hK := twoKCount_bound (actualTwoPairs T) l k B f hf
  rw [actualTwoRows_length] at hJ
  rw [actualTwoPairs_length] at hK
  exact ⟨hJ.trans (Nat.pow_le_pow_right (by decide) (by unfold htwoAggregateWidth; omega)),
    hK.trans (Nat.pow_le_pow_right (by decide) (by unfold htwoAggregateWidth; omega))⟩

theorem twoIntegerScore_bound (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (weight : Fraction)
    (l k B W : ℕ) (f : Fin N→ℕ) (hf : ∀ j,f j+l≤B) (hw : weight.Fits W) :
    (twoIntegerScore (actualTwoRows T) (actualTwoPairs T) weight l k f).natAbs≤2^(W+htwoAggregateWidth N B R r+1) := by
  obtain ⟨hJ,hK⟩:=actualTwoCounts_bound T l k B f hf
  have hn : (weight.numerator*(twoJCount (actualTwoRows T) l k f:ℤ)).natAbs≤2^(W+htwoAggregateWidth N B R r) := by
    simpa [Int.natAbs_mul,pow_add] using Nat.mul_le_mul hw.1 hJ
  have hd : ((weight.denominator:ℤ)*(twoKCount (actualTwoPairs T) l k f:ℤ)).natAbs≤2^(W+htwoAggregateWidth N B R r) := by
    simpa [Int.natAbs_mul,pow_add] using Nat.mul_le_mul hw.2 hK
  unfold twoIntegerScore
  exact (Int.natAbs_sub_le _ _).trans (by rw [pow_succ]; omega)

theorem actualTwoPrefixCounts_bound {p l : ℕ} (T : SolvedTable (Fin R) (Fin r) Z (Fin N))
    (k : ℕ) (pre : Fin p→Fin N) :
    twoJCount (actualTwoRows T) l k (occurrenceCount pre)≤2^(htwoAggregateWidth N (p+l) R r) ∧
    twoKCount (actualTwoPairs T) l k (occurrenceCount pre)≤2^(htwoAggregateWidth N (p+l) R r) :=
  actualTwoCounts_bound T l k (p+l) (occurrenceCount pre) (htwo_prefix_counts_fits pre)

end SharpSparseBases.Algorithm
