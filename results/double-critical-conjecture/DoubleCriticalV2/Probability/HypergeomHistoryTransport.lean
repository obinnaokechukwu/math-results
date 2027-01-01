module

public import DoubleCriticalV2.Probability.HypergeomPhases
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Prod

/-! Exact independent phase history equivalence used in revised §5.5.
The nested history is not an assumed distribution: every phase permutation
is a coordinate in a finite product and this equivalence preserves all
coordinates, including unused positions. -/

@[expose] public section
namespace DoubleCritical.V2Coverage

open scoped BigOperators
open Finset DoubleCritical.FiniteExposure

noncomputable section
local instance hypergeomHistoryTransportPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

universe u

/-- Enumerate a full function of n samples as the existing v1 nested
product, adding the last coordinate at each step. -/
def historyEquiv (Ω : Type u) : (n : ℕ) → (Fin n→Ω) ≃ History (fun _ => Ω) n
  | 0 =>
    { toFun := fun _ => PUnit.unit
      invFun := fun _ i => Fin.elim0 i
      left_inv := by intro f; funext i; exact Fin.elim0 i
      right_inv := by intro x; cases x; rfl }
  | n+1 =>
    { toFun := fun f => (historyEquiv Ω n (fun i => f i.castSucc),f (Fin.last n))
      invFun := fun ω => Fin.lastCases ω.2 ((historyEquiv Ω n).symm ω.1)
      left_inv := by
        intro f
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · simp
      right_inv := by
        intro ω
        apply Prod.ext
        · change historyEquiv Ω n
            (fun i => Fin.lastCases ω.2 ((historyEquiv Ω n).symm ω.1) i.castSucc) = ω.1
          have he : (fun i : Fin n => Fin.lastCases ω.2 ((historyEquiv Ω n).symm ω.1) i.castSucc) =
              (historyEquiv Ω n).symm ω.1 := by funext i; simp
          rw [he,Equiv.apply_symm_apply]
        · simp }

theorem historyEquiv_succ {Ω : Type u} (n : ℕ) (f : Fin (n+1)→Ω) :
    historyEquiv Ω (n+1) f =
      (historyEquiv Ω n (fun i => f i.castSucc), f (Fin.last n)) := rfl

/-- Membership after n independent phase operations is exactly remaining
in the initial positions and avoiding every phase's selected names. -/
theorem afterPhases_mem_equiv {A : Type*} [Fintype A]
    (U : ℕ→Finset A) (S : Finset A) (n : ℕ)
    (f : Fin n→Equiv.Perm A) (x : A) :
    x ∈ afterPhases U S n (historyEquiv (Equiv.Perm A) n f) ↔
      x ∈ S ∧ ∀ i : Fin n, f i x ∉ U i.val := by
  classical
  induction n with
  | zero =>
    simp [afterPhases]
  | succ n ih =>
    change x ∈ remaining (U n) (afterPhases U S n
      (historyEquiv (Equiv.Perm A) n (fun i => f i.castSucc))) (f (Fin.last n)) ↔ _
    rw [remaining,Finset.mem_filter,ih]
    constructor
    · rintro ⟨⟨hx,hprev⟩,hlast⟩
      refine ⟨hx,?_⟩
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact hlast
      · exact hprev j
    · rintro ⟨hx,hall⟩
      exact ⟨⟨hx,fun j => hall j.castSucc⟩,hall (Fin.last n)⟩

end

end DoubleCritical.V2Coverage
