module
public import WindowTexOriginalParentActuallyRepaintsWholeAndShortGuides
public import WindowTexActualMovingReturnWholeReauthorPutMaterial
public import WindowTexOriginalLateDirectActuallyReachesParentShortHigh
import Lean.Elab.Tactic.Omega
@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal original parent slot reset from actual dispatched Aj/Bc.
Cross the caller instruction in two read-only rows, use the protected
short stripe to reauthor the whole active slot and short A ruler,
then cross back in two echo rows. Both painters are chosen once in
the finite controller; the later branch clears every origin in the
active slot, while the first branch restores its own A1. -/
theorem texOriginalParentActuallyReauthorsReturnedSlot {K p a b : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (firstSlot : Bool) (loB hiB : Fin b → Bool)
    (c : Configuration 3 (TexActualSuccessShiftA p a) b) (entry : c.state=0)
    (Bc B0 : Int) (m : Nat) (kp : 0<K) (mp : 0<m)
    (atBc : c.headB=Bc) (alignment : B0+Int.ofNat (m-1)=Bc-2)
    (chart : ∀ i<m,let w := c.tapeB (B0+Int.ofNat i);
      loB w=decide (i=0) ∧ hiB w=decide (i+1=m))
    (ownsA ownsB grant : Int → Prop)
    (leaseA : ∀ i<K*m,ownsA (c.headA+Int.ofNat i) ∧ grant (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (B0+Int.ofNat i))
    (cross : ∀ i≤2,ownsB (Bc-Int.ofNat i)) :
    let whole := texActualMovingReturnWholeReauthorPutMaterial h0 hN hw ha hA hp firstSlot
    let short := texActualMovingNextSlotShortPutMaterial hw ha hA hp
    let nav := texActualMovingStageNavReadMaterial hN hw ha hA hp
    let shortRead := texActualDetectorFixedShortRead hp ha hA
    let slotLo := fun w=>rulerLowBit (unitRulerBits (nav w))
    let slotHi := fun w=>rulerHighBit (unitRulerBits (nav w))
    let shortLo := fun w=>rulerLowBit (shortRead w)
    let shortHi := fun w=>rulerHighBit (shortRead w)
    let origin := fun w=>texSelectedAllocatorRawOrigin h0 (nav w)
    let permanent := fun w=>consumedPackedKeepB h0 (nav w)
    let build := fun (N : Nat) (put : Fin (TexActualSuccessShiftA p a) → Bool → Bool → Fin (TexActualSuccessShiftA p a)) low=>
      phaseSpliceTable (texSlotKNavTable N put loB hiB)
        (phaseSpliceTable (texOriginalWritebackParkedALeftTable (b:=b) low)
          (texOriginalRetainedSeekParentRight (a:=TexActualSuccessShiftA p a) hiB) (1:Fin 2) (0:Fin 2))
        (Fin.last N) (phaseSpliceOldMode 2 (0:Fin 2))
    let A := build K whole slotLo
    let B := build 1 short shortLo
    let doneA := phaseSpliceNewMode (K+1) (phaseSpliceNewMode 2 (1:Fin 2))
    let doneB := phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1:Fin 2))
    let author := phaseSpliceTable A B doneA (phaseSpliceOldMode 4 (0:Fin 2))
    let authorDone := phaseSpliceNewMode (K+5) doneB
    let authorStart := phaseSpliceOldMode 6 (phaseSpliceOldMode 4 (0:Fin (K+1)))
    let retreat := texOriginalLateDirectTwoPaidBackToShortHigh (a:=TexActualSuccessShiftA p a) (b:=b)
    let head := phaseSpliceTable retreat author (2:Fin 3) authorStart
    let actualDone := phaseSpliceNewMode 3 authorDone
    let enter := texParentTwoStepBIngress (a:=TexActualSuccessShiftA p a) (b:=b)
    let T := phaseSpliceTable head enter actualDone (0:Fin 3)
    let seed := phaseSpliceOldCfg 3 (phaseSpliceOldCfg (K+11) c)
    let R := run T seed
    let width := K*m
    let wholeTime := width+(width+(if K%2=0 then 1 else m))
    let authorTime := wholeTime+(m+(m+m))
    let paid := 2+authorTime+2
    let y := R paid
    (∀ t<paid,(R t).state≠phaseSpliceNewMode (3+(K+11)) (2:Fin 3)) ∧
    y.state=phaseSpliceNewMode (3+(K+11)) (2:Fin 3) ∧ y.headA=c.headA ∧ y.headB=Bc ∧ y.tapeB=c.tapeB ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ i<width,let w:=y.tapeA (c.headA+Int.ofNat i)
      slotLo w=decide (i=0) ∧ slotHi w=decide (i+1=width) ∧ origin w=(firstSlot && decide (i=0)) ∧
      shortLo w=decide (i=0) ∧ shortHi w=decide (i+1=m)) ∧
    (∀ z,permanent (y.tapeA z)=permanent (c.tapeA z)) ∧
    (∀ z,(∀ i<width,z≠c.headA+Int.ofNat i) → y.tapeA z=c.tapeA z) ∧ paid≤(2*K+8)*m := by
  intro whole short nav shortRead slotLo slotHi shortLo shortHi origin permanent build A B doneA doneB author authorDone
    authorStart retreat head actualDone enter T seed R width wholeTime authorTime paid y
  have park : ownsA c.headA := by
    have p : 0<K*m := Nat.mul_pos kp mp
    have hold := (leaseA 0 p).1
    change ownsA (c.headA+0) at hold
    simpa only [Int.add_zero] using hold
  have retreatPaid := texOriginalLateDirectActuallyReachesParentShortHigh c entry Bc atBc ownsA ownsB park cross
  let cut := run retreat c 2
  let v := phaseSpliceView (0:Fin (K+1)) cut
  have vA : v.headA=c.headA := congrArg Configuration.headA retreatPaid.2.1
  have vB : v.headB=B0+Int.ofNat (m-1) := (congrArg Configuration.headB retreatPaid.2.1).trans alignment.symm
  have vTA : v.tapeA=c.tapeA := congrArg Configuration.tapeA retreatPaid.2.1
  have vTB : v.tapeB=c.tapeB := congrArg Configuration.tapeB retreatPaid.2.1
  have navChart (i : Nat) (hi : i<m) : let w := v.tapeB (B0+Int.ofNat i);
      loB w=decide (i=0) ∧ hiB w=decide (i+1=m) := by dsimp only; rw [vTB]; exact chart i hi
  have aLease (i : Nat) (hi : i<K*m) : ownsA (v.headA+Int.ofNat i) ∧ grant (v.headA+Int.ofNat i) := by
    rw [vA]
    exact leaseA i hi
  have wholeKeep (w l h) : permanent (whole w l h)=permanent w :=
    (texActualMovingReturnWholeReauthorPutFieldsMaterial h0 hN hw ha hA hp firstSlot w l h).1
  have shortKeep (w l h) : nav (short w l h)=nav w :=
    (texActualMovingNextSlotShortPutFieldsMaterial hN hw ha hA hp w l h).1
  have wholeLo (w l h) : slotLo (whole w l h)=l := by
    change rulerLowBit (unitRulerBits (nav (whole w l h)))=l
    rw [(texActualMovingReturnWholeReauthorPutFieldsMaterial h0 hN hw ha hA hp firstSlot w l h).2.1]
    exact (rulerTwoBitsRead l h).1
  have wholeHi (w l h) : slotHi (whole w l h)=h := by
    change rulerHighBit (unitRulerBits (nav (whole w l h)))=h
    rw [(texActualMovingReturnWholeReauthorPutFieldsMaterial h0 hN hw ha hA hp firstSlot w l h).2.1]
    exact (rulerTwoBitsRead l h).2
  have homeRead (w l h) : origin (whole w l h)=(firstSlot && l) :=
    (texActualMovingReturnWholeReauthorPutFieldsMaterial h0 hN hw ha hA hp firstSlot w l h).2.2.1
  have clearLo (w l h) : shortLo (whole w l h)=false := by
    change rulerLowBit (shortRead (whole w l h))=false
    have read : shortRead (whole w l h)=rulerTwoBits false false :=
      (texActualMovingReturnWholeReauthorPutFieldsMaterial h0 hN hw ha hA hp firstSlot w l h).2.2.2.1
    rw [read]
    exact (rulerTwoBitsRead false false).1
  have clearHi (w l h) : shortHi (whole w l h)=false := by
    change rulerHighBit (shortRead (whole w l h))=false
    have read : shortRead (whole w l h)=rulerTwoBits false false :=
      (texActualMovingReturnWholeReauthorPutFieldsMaterial h0 hN hw ha hA hp firstSlot w l h).2.2.2.1
    rw [read]
    exact (rulerTwoBitsRead false false).2
  have shortL (w l h) : shortLo (short w l h)=l := by
    change rulerLowBit (shortRead (short w l h))=l
    have read : shortRead (short w l h)=rulerTwoBits l h :=
      (texActualMovingNextSlotShortPutFieldsMaterial hN hw ha hA hp w l h).2.1
    rw [read]
    exact (rulerTwoBitsRead l h).1
  have shortH (w l h) : shortHi (short w l h)=h := by
    change rulerHighBit (shortRead (short w l h))=h
    have read : shortRead (short w l h)=rulerTwoBits l h :=
      (texActualMovingNextSlotShortPutFieldsMaterial hN hw ha hA hp w l h).2.1
    rw [read]
    exact (rulerTwoBitsRead l h).2
  obtain ⟨first,atDone,atA,atB,visits,flags,preserved,outside,bill⟩ :=
    texOriginalParentActuallyRepaintsWholeAndShortGuides whole short permanent nav slotLo slotHi shortLo shortHi origin firstSlot
      wholeKeep shortKeep wholeLo wholeHi homeRead clearLo clearHi shortL shortH
      (consumedPackedKeepB h0) (fun w=>rulerLowBit (unitRulerBits w)) (fun w=>rulerHighBit (unitRulerBits w))
      (texSelectedAllocatorRawOrigin h0) (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) (fun _=>rfl)
      loB hiB v B0 m kp mp rfl vB navChart ownsA ownsB grant aLease leaseB
  let R₁ := run head (phaseSpliceOldCfg (K+11) c)
  let x := R₁ (2+authorTime)
  have headStop : cut.state=2 := congrArg Configuration.state retreatPaid.2.1
  obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst retreat author (2:Fin 3) authorStart c 2 headStop retreatPaid.1
  have init : phaseSpliceView authorStart cut=phaseSpliceOldCfg 6 (phaseSpliceOldCfg 4 v) := rfl
  have authorAt (i : Nat) (hi : 0<i) : R₁ (2+i)=phaseSpliceNewCfg 3
      (run author (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 4 v)) i) := by
    have h := post (i-1)
    rw [show i-1+1=i by omega,init] at h
    exact h
  have ap : 0<authorTime := by dsimp [authorTime,wholeTime]; omega
  let authored := run author (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 4 v)) authorTime
  have xEq : x=phaseSpliceNewCfg 3 authored := authorAt authorTime ap
  have firstHead (t : Nat) (hi : t<2+authorTime) : (R₁ t).state≠actualDone := by
    intro bad
    by_cases small : t≤2
    · have beforeEq : R₁ t=phaseSpliceOldCfg (K+11) (run retreat c t) := pre t small
      rw [beforeEq] at bad
      have h := congrArg Fin.val bad
      have cap := (run retreat c t).state.isLt
      change (run retreat c t).state.val=3+(K+5+5) at h
      omega
    · let i:=t-2
      have time : 2+i=t := by dsimp [i]; omega
      have h := authorAt i (by dsimp [i]; omega)
      rw [time] at h
      rw [h] at bad
      exact first i (by dsimp [i]; omega) (Fin.ext (Nat.add_left_cancel (congrArg Fin.val bad)))
  have xState : x.state=actualDone := by rw [xEq]; exact congrArg (phaseSpliceNewMode 3) atDone
  let z := phaseSpliceView (0:Fin 3) x
  have zA : z.headA=c.headA := by change x.headA=_; rw [xEq]; exact atA.trans vA
  have zB : z.headB=Bc-2 := by change x.headB=_; rw [xEq]; exact atB.trans alignment
  have zTapeB : z.tapeB=c.tapeB := by
    change x.tapeB=_
    rw [xEq]
    exact (visits authorTime le_rfl).1.trans vTB
  have cross' (i : Nat) (hi : i≤2) : ownsB (Bc-2+Int.ofNat i) := by
    have addr : Bc-2+Int.ofNat i=Bc-Int.ofNat (2-i) := by
      have sum:Int.ofNat (2-i)+Int.ofNat i=2:=
        (Int.ofNat_add_ofNat (2-i) i).trans (congrArg Int.ofNat (Nat.sub_add_cancel hi))
      omega
    rw [addr]
    exact cross (2-i) (by omega)
  obtain ⟨returnAt,returnFirst,returnMode,returnB⟩ :=
    texParentTwoStepBIngressMeasured z Bc rfl zB ownsA ownsB (zA.symm ▸ park) cross'
  obtain ⟨pre₂,post₂⟩ := runPhaseSpliceAtFirst head enter actualDone (0:Fin 3)
    (phaseSpliceOldCfg (K+11) c) (2+authorTime) xState firstHead
  have finishAt (i : Nat) (hi : 0<i) : R (2+authorTime+i)=phaseSpliceNewCfg (3+(K+11)) (run enter z i) := by
    have h := post₂ (i-1)
    rw [show i-1+1=i by omega] at h
    exact h
  have final : y=⟨phaseSpliceNewMode (3+(K+11)) (2:Fin 3),z.tapeA,c.tapeB,c.headA,Bc⟩ := by
    have h := finishAt 2 (by decide)
    rw [(returnAt 2 le_rfl).1] at h
    change y=⟨_,z.tapeA,z.tapeB,z.headA,Bc-2+Int.ofNat 2⟩ at h
    rw [zTapeB,zA,show Bc-2+Int.ofNat 2=Bc by change Bc-2+2=Bc; omega] at h
    exact h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht eq
    by_cases early : t≤2+authorTime
    · have beforeEq : R t=phaseSpliceOldCfg 3 (R₁ t) := pre₂ t early
      rw [beforeEq] at eq
      have h := congrArg Fin.val eq
      have cap := (R₁ t).state.isLt
      change (R₁ t).state.val=3+(K+11)+2 at h
      omega
    · let i:=t-(2+authorTime)
      have time : 2+authorTime+i=t := by dsimp [i]; omega
      have h := finishAt i (by dsimp [i]; omega)
      rw [time] at h
      rw [h] at eq
      exact returnFirst i (by dsimp [i,paid] at *; omega) (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)))
  · rw [final]
  · rw [final]
  · rw [final]
  · rw [final]
  · intro t ht
    by_cases early : t≤2+authorTime
    · have beforeEq : R t=phaseSpliceOldCfg 3 (R₁ t) := pre₂ t early
      rw [beforeEq]
      by_cases small : t≤2
      · have oldEq : R₁ t=phaseSpliceOldCfg (K+11) (run retreat c t) := pre t small
        rw [oldEq]
        exact retreatPaid.2.2 t small
      · let i:=t-2
        have time : 2+i=t := by dsimp [i]; omega
        have h := authorAt i (by dsimp [i]; omega)
        rw [time] at h
        rw [h]
        exact (visits i (by dsimp [i] at *; omega)).2
    · let i:=t-(2+authorTime)
      have time : 2+authorTime+i=t := by dsimp [i]; omega
      have h := finishAt i (by dsimp [i]; omega)
      rw [time] at h
      rw [h]
      exact (returnAt i (by dsimp [paid,i] at *; omega)).2
  · intro i hi
    rw [final]
    change (let w:=x.tapeA (c.headA+Int.ofNat i);
      slotLo w=decide (i=0) ∧ slotHi w=decide (i+1=width) ∧ origin w=(firstSlot && decide (i=0)) ∧
      shortLo w=decide (i=0) ∧ shortHi w=decide (i+1=m))
    rw [xEq,←vA]
    exact flags i hi
  · intro w
    rw [final]
    change permanent (x.tapeA w)=permanent (c.tapeA w)
    rw [xEq]
    exact (preserved w).trans (congrArg permanent (congrFun vTA w))
  · intro w away
    rw [final]
    change x.tapeA w=c.tapeA w
    rw [xEq]
    exact (outside w (by simpa [vA] using away)).trans (congrFun vTA w)
  · have eq : (2*K+8)*m=(2*K+4)*m+4*m := by
      rw [show 2*K+8=2*K+4+4 by omega,Nat.add_mul]
    rw [eq]
    dsimp [paid]
    have four : 4≤4*m := by omega
    omega

end TwoTapes.Physical.Preparation
