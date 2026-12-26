module
public import SharpSparseBases.AlgorithmHits
public import SharpSparseBases.AlgorithmPaired
public import SharpSparseBases.WeightedGreedy
import all SharpSparseBases.WeightedGreedy
import Mathlib.Tactic

/-! # Literal coefficient terms for the weighted last-column score
A column token carries its original position. A pair-penalty term
fixes the two original positions and their two possible values; all
other positions are handled by the truncated coefficient table. -/

@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.Algorithm

abbrev ColumnToken (b N : ℕ) := Fin b × Fin N

def tokenWord {b N : ℕ} (Y : WeightedMarked.Sample N b) : List (ColumnToken b N) :=
  List.ofFn fun i => (i,Y i)

def hitScoreTerm {b N : ℕ} (I : Finset (Fin N)) (k : ℕ) (c : ℚ) :
    CoefficientTerm (ColumnToken b N) :=
  ⟨c,[k,0],[k,0],fun j => hitFactor false (decide (j.2∈I)),by simp [BoundedDegree]⟩

def pairScoreTerm {b N : ℕ} (I : Finset (Fin N)) (k : ℕ) (c : ℚ)
    (i j : Fin b) (a d : Fin N) : CoefficientTerm (ColumnToken b N) :=
  ⟨c,[k,0],[k,0],fun tok =>
    hitFactor (decide (tok.1=i ∨ tok.1=j))
      (decide (tok.2∈I ∧ (tok.1=i → tok.2=a) ∧ (tok.1=j → tok.2=d))),
      by simp [BoundedDegree]⟩

def pairedScoreTerm {b N : ℕ} (I Ic J Jc : Finset (Fin N)) (k : ℕ) (c : ℚ) :
    CoefficientTerm (ColumnToken b N) :=
  ⟨c,[k,1,k,1],[k,1,k,1],fun tok => pairedMarkedFactor
    (decide (tok.2∈I)) (decide (tok.2∈Ic)) (decide (tok.2∈J)) (decide (tok.2∈Jc)),
      by simp [BoundedDegree]⟩

theorem hitScoreTerm_realized {b N : ℕ} (I : Finset (Fin N)) (k : ℕ) (c : ℚ)
    (Y : WeightedMarked.Sample N b) :
    ((realizedCoefficient (hitScoreTerm (b:=b) I k c).factors [k,0] (tokenWord Y) : ℚ) : ℝ) =
      ∑ D∈WeightedMarked.witnessSets b k,WeightedMarked.indicator (WeightedMarked.success I Y D) := by
  classical
  unfold realizedCoefficient tokenWord
  rw [List.map_ofFn]
  change ((expansionCoeff (List.ofFn fun j => hitFactor false (decide (Y j∈I))) [k,0] : ℕ) : ℝ) = _
  rw [hitCoefficient_sets]
  push_cast
  apply Finset.sum_congr rfl
  intro D _
  unfold WeightedMarked.indicator WeightedMarked.success
  have he : ((∀ j : Fin b, False → j∈D) ∧ (∀ j∈D,decide (Y j∈I)=true)) ↔ (∀ j∈D,Y j∈I) := by simp
  congr 1
  exact propext he

theorem pairScoreTerm_realized {b N : ℕ} (I : Finset (Fin N)) (k : ℕ) (c : ℚ)
    (i j : Fin b) (a d : Fin N) (Y : WeightedMarked.Sample N b) :
    ((realizedCoefficient (pairScoreTerm I k c i j a d).factors [k,0] (tokenWord Y) : ℚ) : ℝ) =
      ∑ D∈WeightedMarked.witnessSets b k,WeightedMarked.indicator
        (i∈D ∧ j∈D ∧ WeightedMarked.success I Y D ∧ Y i=a ∧ Y j=d) := by
  classical
  unfold realizedCoefficient tokenWord
  rw [List.map_ofFn]
  change ((expansionCoeff (List.ofFn fun v =>
    hitFactor (decide (v=i ∨ v=j))
      (decide (Y v∈I ∧ (v=i → Y v=a) ∧ (v=j → Y v=d)))) [k,0] : ℕ) : ℝ) = _
  rw [hitCoefficient_sets]
  push_cast
  apply Finset.sum_congr rfl
  intro D _
  unfold WeightedMarked.indicator WeightedMarked.success
  simp only [decide_eq_true_eq]
  have he : ((∀ v : Fin b, v=i ∨ v=j → v∈D) ∧
      (∀ v∈D,Y v∈I ∧ (v=i → Y v=a) ∧ (v=j → Y v=d))) ↔
      i∈D ∧ j∈D ∧ (∀ v∈D,Y v∈I) ∧ Y i=a ∧ Y j=d := by
    constructor
    · intro h
      have hi := h.1 i (Or.inl rfl)
      have hj := h.1 j (Or.inr rfl)
      exact ⟨hi,hj,fun v hv => (h.2 v hv).1,(h.2 i hi).2.1 rfl,(h.2 j hj).2.2 rfl⟩
    · rintro ⟨hi,hj,hs,ha,hd⟩
      refine ⟨?_,?_⟩
      · intro v hv
        rcases hv with rfl | rfl
        · exact hi
        · exact hj
      · intro v hv
        exact ⟨hs v hv,fun he => he.symm ▸ ha,fun he => he.symm ▸ hd⟩
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact (h₂ (he.mp h₁)).elim
  · exact (h₁ (he.mpr h₂)).elim
  · rfl

theorem pairedScoreTerm_realized {b N : ℕ} (I Ic J Jc : Finset (Fin N)) (k : ℕ)
    (c : ℚ) (Y : WeightedMarked.Sample N b) :
    ((realizedCoefficient (pairedScoreTerm (b:=b) I Ic J Jc k c).factors [k,1,k,1]
      (tokenWord Y) : ℚ) : ℝ) =
      WeightedMarked.Zrow k I Ic Y * WeightedMarked.Zrow k J Jc Y := by
  unfold realizedCoefficient tokenWord
  rw [List.map_ofFn]
  norm_cast
  exact pairedMarked_Zrow k I Ic J Jc Y

end SharpSparseBases.Algorithm
