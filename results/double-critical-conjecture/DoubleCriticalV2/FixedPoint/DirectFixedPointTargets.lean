module

public import DoubleCritical.FixedPointExtensionMaximum
public import DoubleCritical.OuterTargets
public import DoubleCriticalV2.Final.DirectBudgets
public import Mathlib.Data.Fintype.Card

/-! Revised §8: target templates are chosen before the cube dimension.
The original graph occurs once; each auxiliary factor is one copy of P. -/

@[expose] public section
namespace DoubleCritical.FixedPointRequests

open ProductIsolation V2

variable {V W : Type} [Fintype V] [Fintype W]

abbrev QualifyingTargets (F : SimpleGraph V) := {X : Set V // Qualifies F X}

noncomputable instance (F : SimpleGraph V) : Fintype (QualifyingTargets F) :=
  Fintype.ofFinite _

abbrev DirectFixedPointTargets (F : SimpleGraph V) (P : SimpleGraph W) (N : ℕ) :=
  (Fin N × LossOneEdges P) ⊕ QualifyingTargets F

theorem direct_fixed_point_target_count (F : SimpleGraph V) (P : SimpleGraph W) (N : ℕ) :
    Fintype.card (DirectFixedPointTargets F P N) ≤
      directTargetBound N (Fintype.card W) (Fintype.card V) := by
  classical
  have hP : Fintype.card (LossOneEdges P) ≤ Fintype.card (W×W) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hF : Fintype.card (QualifyingTargets F) ≤ Fintype.card (Set V) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  rw [Fintype.card_prod,←pow_two] at hP
  rw [Fintype.card_set] at hF
  change Fintype.card ((Fin N × LossOneEdges P) ⊕ QualifyingTargets F) ≤
    directTargetBound N (Fintype.card W) (Fintype.card V)
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,directTargetBound]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hP) hF

/-- Choose finite obstruction bounds once over the finite templates, not
over a target list whose size depends on the eventual cube dimension. -/
theorem uniform_template_bounds {T : Type} [Fintype T]
    {J L : T → Type} [∀ t,Fintype (J t)] (B : ∀ t,J t → Finset (L t)) :
    ∃ b s0 j : ℕ,
      (∀ t,Fintype.card (J t)≤b) ∧
      (∀ t g,(B t g).card≤s0) ∧
      s0*(b+4)≤2^j := by
  classical
  let b := Finset.univ.sup (fun t : T => Fintype.card (J t))
  let s := fun t : T => Finset.univ.sup (fun g : J t => (B t g).card)
  let s0 := Finset.univ.sup s
  refine ⟨b,s0,s0*(b+4),?_,?_,ExplicitGrowth.nat_le_two_pow _⟩
  · intro t
    exact Finset.le_sup (f:=fun u : T => Fintype.card (J u)) (Finset.mem_univ t)
  · intro t g
    exact (Finset.le_sup (f:=fun h : J t => (B t h).card) (Finset.mem_univ g)).trans
      (Finset.le_sup (f:=s) (Finset.mem_univ t))

end DoubleCritical.FixedPointRequests
