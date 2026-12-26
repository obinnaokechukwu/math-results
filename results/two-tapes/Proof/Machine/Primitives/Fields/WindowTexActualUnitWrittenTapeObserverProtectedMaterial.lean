module
public import WindowTexUnitFiveRecordReplay

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Identical actual five-record writer invariant for the whole stationary observer codomain. Every real local setter write preserves the observed field by its supplied per-word law. -/
theorem texActualUnitWrittenTapeObserverProtectedMaterial {b : Nat} {OB : Type}
    (edit : Fin b → Fin b → Fin 5 → Fin b) (center : Fin b)
    (C : Int) (old : Int → Fin b) (keep : Fin b → OB)
    (ownedOnly : ∀ i w, keep (edit center w i)=keep w) (j : Nat) (z : Int) :
    keep (texUnitWrittenTape edit center C old j z)=keep (old z) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [texUnitWrittenTape]
    by_cases live : j<5
    · rw [dite_eq_left live]
      dsimp only
      by_cases here : z=C+Int.ofNat (4-j)
      · subst z
        simp only [overwrite,ite_true]
        exact ownedOnly _ _
      · simpa only [overwrite,ite_eq_right here] using ih
    · rw [dite_eq_right live]
      exact ih

end TwoTapes.Physical.Preparation
