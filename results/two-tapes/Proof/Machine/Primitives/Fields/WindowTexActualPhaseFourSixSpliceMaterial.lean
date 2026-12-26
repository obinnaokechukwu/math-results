module
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Generic finite physical four-plus-six phase splice; the supplied
first arrival and ownership facts are subsequently discharged from
the actual Bc-entering and zero-preparation theorems. No trace is
asserted here beyond consequences of those exact run facts. -/
theorem texActualPhaseFourSixSpliceMaterial {a b : Nat}
    (old : Table 4 a b) (next : Table 6 a b)
    (c : Configuration 4 a b) (p : Nat)
    (hit : (run old c p).state=3)
    (early : ∀ t<p,(run old c t).state≠3)
    (ownsA ownsB : Int→Prop)
    (oldVisits : ∀ t≤p,ownsA (run old c t).headA ∧ ownsB (run old c t).headB) :
    let x := phaseSpliceView (0:Fin 6) (run old c p)
    let Z := run next x
    (∀ t<11,(Z t).state≠5) →
    (Z 11).state=5 →
    (∀ t≤11,ownsA (Z t).headA ∧ ownsB (Z t).headB) →
    let Q := run (phaseSpliceTable old next (3:Fin 4) (0:Fin 6)) (phaseSpliceOldCfg 6 c)
    (∀ t<p+11,(Q t).state≠phaseSpliceNewMode 4 (5:Fin 6)) ∧
    Q (p+11)=phaseSpliceNewCfg 4 (Z 11) ∧
    (Q (p+11)).state=phaseSpliceNewMode 4 (5:Fin 6) ∧
    ∀ t≤p+11,ownsA (Q t).headA ∧ ownsB (Q t).headB := by
  intro x Z nextEarly nextHit nextVisits Q
  obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst old next (3:Fin 4) (0:Fin 6) c p hit early
  have after (i : Nat) (hi : 0<i) : Q (p+i)=phaseSpliceNewCfg 4 (Z i) := by
    have h:=post (i-1)
    rw [show i-1+1=i by omega] at h
    exact h
  have finish : Q (p+11)=phaseSpliceNewCfg 4 (Z 11) := after 11 (by decide)
  refine ⟨?_,finish,?_,?_⟩
  · intro t cap eq
    by_cases h:t≤p
    · have before : Q t=phaseSpliceOldCfg 6 (run old c t) := pre t h
      rw [before] at eq
      have value:=congrArg Fin.val eq
      change (run old c t).state.val=9 at value
      have fit:=(run old c t).state.isLt
      omega
    · let i:=t-p
      have h:=after i (by dsimp [i]; omega)
      rw [show p+i=t by dsimp [i]; omega] at h
      rw [h] at eq
      exact nextEarly i (by dsimp [i]; omega) (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)))
  · rw [finish]
    exact congrArg (phaseSpliceNewMode 4) nextHit
  · intro t ht
    by_cases h:t≤p
    · have before : Q t=phaseSpliceOldCfg 6 (run old c t) := pre t h
      rw [before]; exact oldVisits t h
    · let i:=t-p
      have q:=after i (by dsimp [i]; omega)
      rw [show p+i=t by dsimp [i]; omega] at q
      rw [q]
      exact nextVisits i (by dsimp [i]; omega)

end TwoTapes.Physical.Preparation
