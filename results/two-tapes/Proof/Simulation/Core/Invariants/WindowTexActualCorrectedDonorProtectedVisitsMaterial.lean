module
public import WindowTexActualDonorProtectedMaterial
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
theorem texActualCorrectedDonorProtectedVisitsMaterial {p h b : Nat}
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
    (∀ z,texActualDonorProtectedMaterial hp hh (out.tapeA z)=
      texActualDonorProtectedMaterial hp hh (c.tapeA z)) ∧
    ∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB := by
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
  obtain ⟨traceA,trace,_,homeA,homeB⟩ := unaryShortTwoRewind firstA low z c.headA c.headB e pos rfl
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
  refine ⟨?_,?_⟩
  · intro l
    rw [outA]
    by_cases h : ∃ i<e,l=c.headA+Int.ofNat i
    · obtain ⟨i,hi,rfl⟩ := h
      rw [ink i hi]
      exact texActualDonorProtectedWriteMaterial hp hh _ _ _
    · rw [exterior l (fun i hi eq=>h ⟨i,hi,eq⟩)]
  · intro t ht
    by_cases before : t≤e
    · have same : R t=phaseSpliceOldCfg 4 (run copy c t) := pre t before
      rw [same]
      exact ⟨(stages t before).2.2.2.2.1,(stages t before).2.2.2.2.2.1⟩
    · let i:=t-e
      have ip : 0<i := by omega
      have ie : i≤e+e := by omega
      have eq := after i ip
      rw [show e+i=t by omega] at eq
      rw [eq]
      by_cases first : i≤e
      · exact (traceA i first).2.2.2.2
      · let j:=i-e
        have jp : 0<j := by omega
        have je : j≤e := by omega
        have sum : e+j=i := by omega
        have owns := (trace j jp je).2.2.2.2
        rw [sum] at owns
        exact owns

end TwoTapes.Physical.Preparation
