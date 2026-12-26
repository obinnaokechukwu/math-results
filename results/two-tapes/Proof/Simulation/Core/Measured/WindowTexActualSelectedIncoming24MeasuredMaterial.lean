module
public import WindowTexActualSelectedIncoming24TableMaterial
public import WindowTexActualEpochIncomingCohortAllSlotsWithCapMaterial
public import WindowTexActualSelectedIncomingObserverFactorsMaterial
public import WindowTexActualEpochFreshDistributionBothExitFirstness
public import WindowTexActualEpochMeasuredBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Same fixed 24-state physical incoming distribution from
actual D and A2. The genuine returned mark is sought, the
actual sentinel/empty-prefRead choice selects a real offset or
no move, and both branches enter the same fixed assignment
bank. Full ordered source copy and actual final one-past
B landing are verified by the actual cohort theorem. -/
theorem texActualSelectedIncoming24MeasuredMaterial {a p b k g r : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (hg : 0<r) (filler : Fin g) (reverse : Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (q N m used width : Nat) (mp : 0<m) (fit : used≤m) (room : m≤width) (entry : c.state=0)
    (markChart : ∀ i≤q,texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E lane
      (c.tapeB (c.headB+Int.ofNat i))=decide (i=q))
    (sentinels : ∀ j≤N,texEpochIncomingTemplateStop
      (h:=ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) hp (c.tapeA (c.headA+Int.ofNat (j*width)))=decide (j=N))
    (templates : ∀ j<N,∀ i<m,let x:=c.tapeA (c.headA+Int.ofNat (j*width+i))
      texEpochIncomingTemplatePrefix
        (h:=ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) hp E lane x=decide (i<used) ∧
      (fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)) x=decide (i+1=m))
    (shortLow : 0<N→∀ i<m,rulerLowBit (texActualDetectorFixedShortRead hp ha hA (c.tapeA (c.headA+Int.ofNat i)))=decide (i=0))
    (whole : ∀ j<N,∀ i<width,rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp (c.tapeA (c.headA+Int.ofNat (j*width+i)))))=decide (i+1=width))
    (ownsA ownsB writesA : Int→Prop)
    (leaseA : ∀ i≤N*width,ownsA (c.headA+Int.ofNat i))
    (scratch : ∀ j<N,∀ i<m,writesA (c.headA+Int.ofNat (j*width+i)))
    (markLease : ∀ i≤q,ownsB (c.headB+Int.ofNat i))
    (freshLease : 0<N→0<used→∀ i≤3*m+1,ownsB (signedRulerAddress (c.headB+Int.ofNat q) (texWindowTemplateBMotion reverse) i))
    (sourceLease : ∀ i≤N*used,
      ownsB (texWindowTemplateBAddress reverse
        (if N=0∨used=0 then c.headB+Int.ofNat q
         else signedRulerAddress (c.headB+Int.ofNat q) (texWindowTemplateBMotion reverse) (3*m+1)) i)) :
    let T:=texActualSelectedIncoming24TableMaterial hN hw ha hA hp hd hh hr E lane hg filler reverse
    let seed:=phaseSpliceOldCfg 5 (phaseSpliceOldCfg 17 c)
    let start:=if N=0∨used=0 then c.headB+Int.ofNat q
      else signedRulerAddress (c.headB+Int.ofNat q) (texWindowTemplateBMotion reverse) (3*m+1)
    let paid:=q+1+(if N=0∨used=0 then 1 else 6*m+2)+(N*(width+3)+1)
    let R:=run T seed
    let y:=R paid
    TexEpochMeasuredBankCut T seed paid 23 ownsA ownsB ∧ y.headA=c.headA+Int.ofNat (N*width) ∧
    y.headB=texWindowTemplateBAddress reverse start (N*used) ∧ y.tapeB=c.tapeB ∧
    (∀ j<N,∀ i<m,texEpochIncomingSlotDatum
      (h:=ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) hp E
        (y.tapeA (c.headA+Int.ofNat (j*width+i))) lane=
      if i<used then ((texSharedWindowLaneWord hp hd hh hr E
        (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (texWindowTemplateBAddress reverse start (j*used+i)))) lane).1,true)
      else (filler,false)) ∧
    (∀ z,texEpochIncomingSlotProtected hp (y.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀ j≠lane,∀ z,texEpochIncomingSlotDatum hp E (y.tapeA z) j=texEpochIncomingSlotDatum hp E (c.tapeA z) j) := by
  intro T seed start paid R y
  let mark:=texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E lane
  let seek:=texEpochActualBRightSeekTable (a:=TexActualSuccessShiftA p a) mark
  let sentinel:=texEpochIncomingTemplateStop (h:=ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) hp
  let prefRead:=texEpochIncomingTemplatePrefix (h:=ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) hp E lane
  let low:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
  let cap:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
  let high:=fun w=>rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
  let fresh:=texEpochFreshDistributionStartTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) sentinel prefRead low cap reverse
  let assign:=texEpochIncomingCohortTable hp hd hh hr E lane hg prefRead cap high sentinel filler reverse
  let firstPaid:=q+1
  let v:=run seek c firstPaid
  have parkA : ownsA c.headA := by simpa using leaseA 0 (Nat.zero_le _)
  have first:=texActualSelectedIncomingReturnedSeekMaterial hp hd hh hr hg E lane c q entry markChart ownsA ownsB parkA markLease
  have cut1 : TexEpochMeasuredBankCut seek c firstPaid 1 ownsA ownsB :=
    ⟨first.1,congrArg Configuration.state first.2.1,first.2.2⟩
  let fIn:=phaseSpliceView (0:Fin 3) v
  have fPose : fIn=⟨0,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat q⟩ := by
    unfold fIn v firstPaid
    rw [first.2.1]
    rfl
  have fSent : sentinel (fIn.tapeA fIn.headA)=decide (N=0) := by
    rw [fPose]
    have h:=sentinels 0 (Nat.zero_le N)
    have addr : c.headA+Int.ofNat (0*width)=c.headA := by simp
    rw [addr] at h
    exact h.trans (decide_eq_decide.mpr eq_comm)
  have fPrefix (positive : 0<N) : prefRead (fIn.tapeA fIn.headA)=decide (0<used) := by
    rw [fPose]
    simpa using (templates 0 positive 0 mp).1
  have fShort (np : 0<N) (_ : 0<used) (i : Nat) (hi : i<m) :
      let w:=fIn.tapeA (fIn.headA+Int.ofNat i)
      low w=decide (i=0) ∧ cap w=decide (i+1=m) := by
    rw [fPose]
    exact ⟨shortLow np i hi,by simpa using (templates 0 np i hi).2⟩
  have fParkA : ownsA fIn.headA := by rw [fPose]; exact parkA
  have fParkB : ownsB fIn.headB := by rw [fPose]; exact markLease _ (Nat.le_refl _)
  have fLeaseA (np : 0<N) (_ : 0<used) (i : Nat) (hi : i<m) : ownsA (fIn.headA+Int.ofNat i) := by
    rw [fPose]
    have h : width≤N*width := by simpa using Nat.mul_le_mul_right width (by omega : 1≤N)
    exact leaseA i (by omega)
  have fLeaseB (np : 0<N) (up : 0<used) (i : Nat) (hi : i≤3*m+1) :
      ownsB (signedRulerAddress fIn.headB (texWindowTemplateBMotion reverse) i) := by
    rw [fPose]
    exact freshLease np up i hi
  let fPaid:=if N=0∨used=0 then 1 else 6*m+2
  let fEnd : Fin 17:=if N=0∨used=0 then 2 else 16
  let fSeed:=phaseSpliceOldCfg 14 fIn
  have fMeasured:=texEpochActualFreshDistributionStart hp E lane low cap reverse fIn N m used mp rfl
    fSent fPrefix fShort ownsA ownsB fParkA fParkB fLeaseA fLeaseB
  have fSeedEq : fSeed=phaseSpliceView (0:Fin 17) v := rfl
  have fCut : TexEpochMeasuredBankCut fresh (phaseSpliceView (0:Fin 17) v) fPaid fEnd ownsA ownsB := by
    rw [←fSeedEq]
    exact ⟨fMeasured.1,congrArg Configuration.state fMeasured.2.1,fMeasured.2.2⟩
  let A:=phaseSpliceTable seek fresh (1:Fin 2) (0:Fin 17)
  let aSeed:=phaseSpliceOldCfg 17 c
  let aPaid:=firstPaid+fPaid
  let aOut:=run A aSeed aPaid
  have fPos : 0<fPaid := by unfold fPaid; split <;> omega
  obtain ⟨aCut,aEnd⟩:=texEpochMeasuredBankAppend seek fresh c firstPaid fPaid (1:Fin 2) 0 fEnd
    ownsA ownsB cut1 fCut fPos
  have aPose : aOut=⟨phaseSpliceNewMode 2 fEnd,c.tapeA,c.tapeB,c.headA,start⟩ := by
    change run A aSeed aPaid=_
    have aEnd' : run A aSeed aPaid=phaseSpliceNewCfg 2
      (run fresh (phaseSpliceView (0:Fin 17) v) fPaid) := aEnd
    rw [aEnd',←fSeedEq,fMeasured.2.1]
    change (⟨phaseSpliceNewMode 2 fEnd,fIn.tapeA,fIn.tapeB,fIn.headA,
      if N=0∨used=0 then fIn.headB else signedRulerAddress fIn.headB (texWindowTemplateBMotion reverse) (3*m+1)⟩ :
      Configuration 19 _ _)=_
    rw [fPose]
  have fSelected : fEnd=2∨fEnd=16 := by
    unfold fEnd
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have twoFirst:=texEpochFreshDistributionBothExitFirstness sentinel prefRead low cap reverse fSeed fPaid fEnd
    fSelected (congrArg Configuration.state fMeasured.2.1) fMeasured.1
  have firstGates (t : Nat) (ht : t<aPaid) :
      (run A aSeed t).state≠(4:Fin 19) ∧ (run A aSeed t).state≠18 := by
    have join:=runPhaseSpliceAtFirst seek fresh (1:Fin 2) (0:Fin 17) c firstPaid cut1.hit cut1.first
    by_cases before : t≤firstPaid
    · change (run (phaseSpliceTable seek fresh (1:Fin 2) (0:Fin 17)) (phaseSpliceOldCfg 17 c) t).state≠4 ∧ _
      rw [join.1 t before]
      have h : (run seek c t).state.val<2 := (run seek c t).state.isLt
      constructor
      · intro bad
        have e:=congrArg Fin.val bad
        change (run seek c t).state.val=4 at e
        omega
      · intro bad
        have e:=congrArg Fin.val bad
        change (run seek c t).state.val=18 at e
        omega
    · have localT : t-firstPaid-1+1<fPaid := by omega
      have eq : t=firstPaid+(t-firstPaid-1+1) := by omega
      change (run (phaseSpliceTable seek fresh (1:Fin 2) (0:Fin 17)) (phaseSpliceOldCfg 17 c) t).state≠4 ∧ _
      rw [eq,join.2 _,←fSeedEq]
      obtain ⟨no2,no16⟩:=twoFirst _ localT
      constructor
      · intro bad
        have e:=congrArg Fin.val bad
        apply no2
        apply Fin.ext
        change 2+(run fresh fSeed (t-firstPaid-1+1)).state.val=4 at e
        change (run fresh fSeed (t-firstPaid-1+1)).state.val=2
        omega
      · intro bad
        have e:=congrArg Fin.val bad
        apply no16
        apply Fin.ext
        change 2+(run fresh fSeed (t-firstPaid-1+1)).state.val=18 at e
        change (run fresh fSeed (t-firstPaid-1+1)).state.val=16
        omega
  have gates : aOut.state=(4:Fin 19)∨aOut.state=18 := by
    rw [aPose]
    rcases fSelected with h|h
    · rw [h]; exact Or.inl rfl
    · rw [h]; exact Or.inr rfl
  let dSeed:=phaseSpliceView (0:Fin 5) aOut
  have dPose : dSeed=⟨0,c.tapeA,c.tapeB,c.headA,start⟩ := by
    unfold dSeed phaseSpliceView
    rw [aPose]
  have dSent (j : Nat) (hi : j≤N) :
      sentinel (dSeed.tapeA (dSeed.headA+Int.ofNat (j*width)))=decide (j=N) := by
    rw [dPose]; exact sentinels j hi
  have dTemplates (j : Nat) (hj : j<N) (i : Nat) (hi : i<m) :
      let x:=dSeed.tapeA (dSeed.headA+Int.ofNat (j*width+i))
      prefRead x=decide (i<used) ∧ cap x=decide (i+1=m) := by
    rw [dPose]; exact templates j hj i hi
  have dWhole (j : Nat) (hj : j<N) (i : Nat) (hi : i<width) :
      high (dSeed.tapeA (dSeed.headA+Int.ofNat (j*width+i)))=decide (i+1=width) := by
    rw [dPose]; exact whole j hj i hi
  let dPaid:=N*(width+3)+1
  let dOut:=run assign dSeed dPaid
  obtain ⟨dEarly,dHit,dA,dB,dTape,ink,dVisits,dProtected,dOther⟩:=
    texEpochActualIncomingCohortAllSlotsWithCapMaterial hp hd hh hr E lane hg cap high
      (fun x y h=>texActualSelectedIncomingWholeHighFactorsMaterial hN hw ha hA hp x y h) filler reverse dSeed
      m used width N mp fit room rfl dSent dTemplates dWhole ownsA ownsB writesA
      (fun i h=>by rw [dPose]; exact leaseA i h)
      (fun j hj i hi=>by rw [dPose]; exact scratch j hj i hi)
      (fun i hi=>by rw [dPose]; exact sourceLease i hi)
  have join:=texEpochEitherTerminalSpliceAtFirst A assign (4:Fin 19) (18:Fin 19) (0:Fin 5)
    aSeed aPaid gates firstGates
  have bill : paid=aPaid+dPaid := rfl
  have final : y=phaseSpliceNewCfg 19 dOut := by
    have h:=join.2 (dPaid-1)
    rw [show dPaid-1+1=dPaid by dsimp [dPaid]] at h
    change run (texEpochEitherTerminalSplice A assign (4:Fin 19) (18:Fin 19) (0:Fin 5))
      (phaseSpliceOldCfg 5 aSeed) paid=_
    rw [bill]
    exact h
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · intro t ht bad
    by_cases old : t≤aPaid
    · change (run (texEpochEitherTerminalSplice A assign (4:Fin 19) (18:Fin 19) (0:Fin 5))
          (phaseSpliceOldCfg 5 aSeed) t).state=23 at bad
      rw [join.1 t old] at bad
      have e:=congrArg Fin.val bad
      have h:=(run A aSeed t).state.isLt
      change (run A aSeed t).state.val=23 at e
      omega
    · have localT : t-aPaid-1+1<dPaid := by omega
      have eq : t=aPaid+(t-aPaid-1+1) := by omega
      change (run (texEpochEitherTerminalSplice A assign (4:Fin 19) (18:Fin 19) (0:Fin 5)) (phaseSpliceOldCfg 5 aSeed) t).state=23 at bad
      rw [eq,join.2 _] at bad
      have e:=congrArg Fin.val bad
      change 19+(run assign dSeed (t-aPaid-1+1)).state.val=23 at e
      have hitVal : (run assign dSeed (t-aPaid-1+1)).state.val=4 := by omega
      exact dEarly _ localT (Fin.ext hitVal)
  · change y.state=23
    rw [final]
    change phaseSpliceNewMode 19 dOut.state=_
    rw [dHit]
    rfl
  · intro t ht
    by_cases old : t≤aPaid
    · change ownsA (run (texEpochEitherTerminalSplice A assign (4:Fin 19) (18:Fin 19) (0:Fin 5)) (phaseSpliceOldCfg 5 aSeed) t).headA ∧ ownsB (run (texEpochEitherTerminalSplice A assign (4:Fin 19) (18:Fin 19) (0:Fin 5)) (phaseSpliceOldCfg 5 aSeed) t).headB
      rw [join.1 t old]
      exact aCut.visited t old
    · have localT : t-aPaid-1+1≤dPaid := by omega
      have eq : t=aPaid+(t-aPaid-1+1) := by omega
      change ownsA (run (texEpochEitherTerminalSplice A assign (4:Fin 19) (18:Fin 19) (0:Fin 5)) (phaseSpliceOldCfg 5 aSeed) t).headA ∧ ownsB (run (texEpochEitherTerminalSplice A assign (4:Fin 19) (18:Fin 19) (0:Fin 5)) (phaseSpliceOldCfg 5 aSeed) t).headB
      rw [eq,join.2 _]
      exact dVisits _ localT
  · rw [final]
    change dOut.headA=_
    rw [dA,dPose]
  · rw [final]
    change dOut.headB=_
    rw [dB,dPose]
  · rw [final]
    exact dTape.trans (congrArg Configuration.tapeB dPose)
  · intro j hj i hi
    rw [final]
    have h:=ink j hj i hi
    have aEq : dSeed.headA=c.headA := congrArg Configuration.headA dPose
    have bEq : dSeed.headB=start := congrArg Configuration.headB dPose
    have tapeEq : dSeed.tapeB=c.tapeB := congrArg Configuration.tapeB dPose
    rw [aEq,bEq,tapeEq] at h
    exact h
  · intro z
    rw [final]
    have h:=dProtected z
    have tapeEq : dSeed.tapeA=c.tapeA := congrArg Configuration.tapeA dPose
    rw [tapeEq] at h
    exact h
  · intro j ne z
    rw [final]
    have h:=dOther j ne z
    have tapeEq : dSeed.tapeA=c.tapeA := congrArg Configuration.tapeA dPose
    rw [tapeEq] at h
    exact h

end TwoTapes.Physical.Preparation
