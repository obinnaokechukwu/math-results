module
public import SharpSparseBases.AlgorithmSampleTrials
public import SharpSparseBases.WeightedGridBridge
import all SharpSparseBases.WeightedGrid
import all SharpSparseBases.AlgorithmSampleTrials
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)]

/-- Restricting the actual marks to the current requests agrees exactly with
the subtype used by the existence proof. -/
theorem restrictMarks_image (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (S:Finset (Fin C)) (p:GridCell (Fin R) (Fin N) Z) :
    Marks (restrictRemaining E S) p=
      (Marks (fun c:↥S=>E c.val) p).image Subtype.val := by
  classical
  ext c
  constructor
  · intro hc
    have hh := (Finset.mem_filter.mp hc).2
    change p∈(if c∈S then E c else ∅) at hh
    by_cases h:c∈S
    · exact Finset.mem_image.mpr ⟨⟨c,h⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [h] using hh⟩,rfl⟩
    · simp [h] at hh
  · intro hc
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hc
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    simpa [restrictRemaining,a.prop] using (Finset.mem_filter.mp ha).2

theorem restrictMarks_card (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (S:Finset (Fin C)) (p:GridCell (Fin R) (Fin N) Z) :
    (Marks (restrictRemaining E S) p).card=(Marks (fun c:↥S=>E c.val) p).card := by
  rw [restrictMarks_image,Finset.card_image_of_injective _ Subtype.val_injective]

theorem restrictClass_exact (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (S:Finset (Fin C)) (v:ℕ) :
    dyadicClass (restrictRemaining E S) v=dyadicClass (fun c:↥S=>E c.val) v := by
  classical
  ext p
  simp only [dyadicClass,Finset.mem_filter,restrictMarks_card]
  rw [mem_MarkedCells_iff,mem_MarkedCells_iff,restrictMarks_image]
  simp

theorem class_exponent_le_current (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (S:Finset (Fin C)) {v:ℕ}
    (h:(dyadicClass (restrictRemaining E S) v).Nonempty) : 2^v≤S.card := by
  obtain ⟨p,hp⟩:=h
  have hm:2^v≤(Marks (restrictRemaining E S) p).card:=(dyadicClass_card_bounds _ _ hp).1
  rw [restrictMarks_card] at hm
  exact hm.trans (by simpa using (Finset.card_le_univ (Marks (fun c:↥S=>E c.val) p)))

theorem class_trial_index (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (S:Finset (Fin C)) {v:ℕ}
    (h:(dyadicClass (restrictRemaining E S) v).Nonempty) : v∈List.range (S.card+1) := by
  have hv:=class_exponent_le_current E S h
  have hpow0 : ∀ w:ℕ,w≤2^w := by
    intro w
    induction w with
    | zero=>decide
    | succ v ih=>
      have hp:0<2^v:=by positivity
      rw [pow_succ];omega
  exact List.mem_range.mpr (by have := hpow0 v; omega)

end SharpSparseBases.Algorithm
