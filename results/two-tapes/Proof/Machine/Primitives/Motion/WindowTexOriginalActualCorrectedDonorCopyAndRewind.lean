module
public import WindowTexOriginalDirectActualAViewRun
public import WindowTexOriginalCorrectedDonorCopyMeasured
public import WindowUnaryShortTwoRewindFirstDone
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual corrected shelf, read at its own real origin, writes
the independent donor under the selected Aj record. Both heads pay
their rewind to those exact positions; the old physical B never
changes. No token from the former child frame is presumed. -/
theorem texOriginalActualCorrectedDonorCopyAndRewind {p h b : Nat}
    (hp : 0<p) (hh : 0<h) (live low high : Fin b → Bool)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) b)
    (e : Nat) (pos : 0<e) (entry : c.state=0)
    (readChart : ∀ i<e,let w := c.tapeB (c.headB+Int.ofNat i)
      live w=true ∧ low w=decide (i=0) ∧ high w=decide (i+1=e))
    (ownsA ownsB grantA : Int → Prop)
    (leaseA : ∀ i<e,ownsA (c.headA+Int.ofNat i) ∧ grantA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<e,ownsB (c.headB+Int.ofNat i)) :
    let H := texChildHeaderPackedWriter hh
    let donor := fun w : Fin (2*TexOriginalDirectDonorA p h) =>
      texOriginalDirectDonorField hp (stationarySlotOld (by decide : 0<2) w)
    let copy := texOriginalCorrectedDonorCopyTable live low high (texOriginalActualAWriteCorrectedDonor hp hh)
    let back := unaryShortTwoRewindTable (fun w=>H.first (donor w)) low
    let T := phaseSpliceTable copy back (1 : Fin 2) (0 : Fin 4)
    let R := run T (phaseSpliceOldCfg 4 c)
    let paid := e+(e+e)
    let out := R paid
    (∀ t<paid,(R t).state≠phaseSpliceNewMode 2 (3 : Fin 4)) ∧
    out.state=phaseSpliceNewMode 2 (3 : Fin 4) ∧ out.headA=c.headA ∧ out.headB=c.headB ∧ out.tapeB=c.tapeB ∧
    (∀ i<e,let w := donor (out.tapeA (c.headA+Int.ofNat i))
      H.token w=true ∧ H.first w=decide (i=0) ∧ H.last w=decide (i+1=e)) ∧
    (∀ z,stationarySlotPayload (by decide : 0<2) (out.tapeA z)=
      stationarySlotPayload (by decide : 0<2) (c.tapeA z)) ∧
    (∀ z,H.preserved (donor (out.tapeA z))=H.preserved (donor (c.tapeA z))) ∧
    ∀ z,out.tapeA z≠c.tapeA z → grantA z := by
  intro H donor copy back T R paid out
  let x := run copy c e
  have stages := texOriginalCorrectedDonorCopyMeasured live low high
    (texOriginalActualAWriteCorrectedDonor hp hh) c entry e pos readChart ownsA ownsB grantA leaseA leaseB
  obtain ⟨stop,a,b,heldB,_,_,ink,exterior⟩ := stages e (Nat.le_refl _)
  have mode : x.state=1 := stop.trans (ite_eq_left rfl)
  have early (t : Nat) (cap : t<e) : (run copy c t).state≠1 := by
    have zero := (stages t (Nat.le_of_lt cap)).1.trans (ite_eq_right (Nat.ne_of_lt cap))
    rw [zero]
    decide
  have rewindA : x.headA=c.headA+Int.ofNat (e-1) := a.trans (congrArg (fun n=>c.headA+Int.ofNat n) (Nat.min_eq_right (Nat.sub_le _ _)))
  have rewindB : x.headB=c.headB+Int.ofNat (e-1) := b.trans (congrArg (fun n=>c.headB+Int.ofNat n) (Nat.min_eq_right (Nat.sub_le _ _)))
  have flags (i : Nat) (cap : i<e) :
      let w := donor (x.tapeA (c.headA+Int.ofNat i))
      H.token w=true ∧ H.first w=decide (i=0) ∧ H.last w=decide (i+1=e) := by
    intro w
    change H.token (donor (x.tapeA (c.headA+Int.ofNat i)))=true ∧
      H.first (donor (x.tapeA (c.headA+Int.ofNat i)))=decide (i=0) ∧
      H.last (donor (x.tapeA (c.headA+Int.ofNat i)))=decide (i+1=e)
    have actual : x.tapeA (c.headA+Int.ofNat i)=
        texOriginalActualAWriteCorrectedDonor hp hh (c.tapeA (c.headA+Int.ofNat i))
          (decide (i=0)) (decide (i+1=e)) := by
      calc
        _ = texOriginalActualAWriteCorrectedDonor hp hh (c.tapeA (c.headA+Int.ofNat i))
              (low (c.tapeB (c.headB+Int.ofNat i))) (high (c.tapeB (c.headB+Int.ofNat i))) :=
            ink i cap
        _ = _ := by rw [(readChart i cap).2.1,(readChart i cap).2.2]
    rw [actual]
    exact (texOriginalActualAWriteCorrectedDonorFields hp hh _ _ _).2.2.2.2.2
  let z := phaseSpliceView (0 : Fin 2) x
  let firstA := fun w=>H.first (donor w)
  have lowA (i : Nat) (cap : i<e) : firstA (z.tapeA (c.headA+Int.ofNat i))=decide (i=0) :=
    (flags i cap).2.1
  have lowB (i : Nat) (cap : i<e) : low (z.tapeB (c.headB+Int.ofNat i))=decide (i=0) := by
    change low (x.tapeB (c.headB+Int.ofNat i))=_
    rw [heldB]
    exact (readChart i cap).2.1
  obtain ⟨finalMode,noEarlier⟩ := unaryShortTwoRewindFirstDone firstA low z c.headA c.headB e pos rfl
    rewindA rewindB lowA lowB ownsA ownsB (fun i hi=>(leaseA i hi).1) leaseB
  obtain ⟨_,trace,_,homeA,homeB⟩ := unaryShortTwoRewind firstA low z c.headA c.headB e pos rfl
    rewindA rewindB lowA lowB ownsA ownsB (fun i hi=>(leaseA i hi).1) leaseB
  obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst copy back (1 : Fin 2) (0 : Fin 4) c e mode early
  have init : phaseSpliceView (0 : Fin 4) x=phaseSpliceOldCfg 2 z := rfl
  have after (i : Nat) (p : 0<i) : R (e+i)=phaseSpliceNewCfg 2 (run back (phaseSpliceOldCfg 2 z) i) := by
    have h := post (i-1)
    rw [show i-1+1=i by omega,init] at h
    exact h
  have finish : out=phaseSpliceNewCfg 2 (run back (phaseSpliceOldCfg 2 z) (e+e)) :=
    after _ (by omega)
  have outA : out.tapeA=x.tapeA := by rw [finish]; exact (trace e pos (Nat.le_refl _)).2.2.1
  have outB : out.tapeB=x.tapeB := by rw [finish]; exact (trace e pos (Nat.le_refl _)).2.2.2.1
  refine ⟨?_,?_,?_,?_,outB.trans heldB,?_,?_,?_,?_⟩
  · intro t cap bad
    by_cases h : t≤e
    · have before : R t=phaseSpliceOldCfg 4 (run copy c t) := pre t h
      rw [before] at bad
      have val := congrArg Fin.val bad
      change (run copy c t).state.val=2+3 at val
      have limit := (run copy c t).state.isLt
      omega
    · let i := t-e
      have time : e+i=t := by dsimp [i]; omega
      have h := after i (by dsimp [i]; omega)
      rw [time] at h
      rw [h] at bad
      apply noEarlier i (by change t<e+(e+e) at cap; dsimp [i]; omega)
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val bad))
  · rw [finish]
    exact congrArg (phaseSpliceNewMode 2) finalMode
  · rw [finish]
    exact homeA
  · rw [finish]
    exact homeB
  · intro i hi
    rw [outA]
    exact flags i hi
  · intro l
    rw [outA]
    by_cases h : ∃ i<e,l=c.headA+Int.ofNat i
    · obtain ⟨i,hi,rfl⟩ := h
      rw [ink i hi]
      exact (texOriginalActualAWriteCorrectedDonorFields hp hh _ _ _).1
    · rw [exterior l (fun i hi eq=>h ⟨i,hi,eq⟩)]
  · intro l
    rw [outA]
    by_cases h : ∃ i<e,l=c.headA+Int.ofNat i
    · obtain ⟨i,hi,rfl⟩ := h
      rw [ink i hi]
      exact (texOriginalActualAWriteCorrectedDonorFields hp hh _ _ _).2.2.2.2.1
    · rw [exterior l (fun i hi eq=>h ⟨i,hi,eq⟩)]
  · intro l changed
    rw [outA] at changed
    by_cases h : ∃ i<e,l=c.headA+Int.ofNat i
    · obtain ⟨i,hi,rfl⟩ := h
      exact (leaseA i hi).2
    · exact False.elim (changed (exterior l (fun i hi eq=>h ⟨i,hi,eq⟩)))

end TwoTapes.Physical.Preparation
