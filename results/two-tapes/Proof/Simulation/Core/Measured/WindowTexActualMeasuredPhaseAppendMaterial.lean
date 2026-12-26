module
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Composition of two genuinely measured finite phases even when
the first/second alter physical words. The exact actual splice
seed and each actual prefix are part of the statement. -/
theorem texActualMeasuredPhaseAppendMaterial {n m a b : Nat}
    (old : Table n a b) (next : Table m a b) (c : Configuration n a b)
    (p q : Nat) (positive : 0<q)
    (handoff : Fin n) (launch stop : Fin m)
    (hit : (run old c p).state=handoff)
    (early : ∀ t<p,(run old c t).state≠handoff)
    (ownsA ownsB : Int→Prop)
    (oldVisits : ∀ t≤p,ownsA (run old c t).headA ∧ ownsB (run old c t).headB) :
    let x := phaseSpliceView launch (run old c p)
    let Z := run next x
    (∀ t<q,(Z t).state≠stop) →
    (Z q).state=stop →
    (∀ t≤q,ownsA (Z t).headA ∧ ownsB (Z t).headB) →
    let R := run (phaseSpliceTable old next handoff launch) (phaseSpliceOldCfg m c)
    (∀ t<p+q,(R t).state≠phaseSpliceNewMode n stop) ∧
    R (p+q)=phaseSpliceNewCfg n (Z q) ∧
    (R (p+q)).state=phaseSpliceNewMode n stop ∧
    ∀ t≤p+q,ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro x Z nextEarly nextHit nextVisits R
  obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst old next handoff launch c p hit early
  have after (i : Nat) (hi : 0<i) : R (p+i)=phaseSpliceNewCfg n (Z i) := by
    have h:=post (i-1)
    rw [show i-1+1=i by omega] at h
    exact h
  have finish : R (p+q)=phaseSpliceNewCfg n (Z q) := after q positive
  refine ⟨?_,finish,?_,?_⟩
  · intro t cap eq
    by_cases h:t≤p
    · have before : R t=phaseSpliceOldCfg m (run old c t) := pre t h
      rw [before] at eq
      have value:=congrArg Fin.val eq
      change (run old c t).state.val=n+stop.val at value
      have fit:=(run old c t).state.isLt
      omega
    · let i:=t-p
      have h:=after i (by dsimp [i]; omega)
      rw [show p+i=t by dsimp [i]; omega] at h
      rw [h] at eq
      exact nextEarly i (by dsimp [i]; omega) (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)))
  · rw [finish]
    exact congrArg (phaseSpliceNewMode n) nextHit
  · intro t ht
    by_cases h:t≤p
    · have before : R t=phaseSpliceOldCfg m (run old c t) := pre t h
      rw [before]; exact oldVisits t h
    · let i:=t-p
      have q:=after i (by dsimp [i]; omega)
      rw [show p+i=t by dsimp [i]; omega] at q
      rw [q]
      exact nextVisits i (by dsimp [i]; omega)

end TwoTapes.Physical.Preparation
