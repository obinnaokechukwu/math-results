module
public import WindowTexActualFirstReturnCue79ActualMeasuredMaterial
public import WindowTexActualFirstReturnCueLocalBankRawExteriorMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Same actual fixed physical run, exposing raw B word equality
strictly outside the real indexed tuple-writing interval, including
inside the newly authored cue station. Outer cues may change. -/
theorem texActualFirstReturnCue79ActualRawExteriorAndMirrorDigitsMeasuredMaterial {a b p h k g : Nat}
    (hk : 0<k) (G : (Fin (k+1)→Bool)≃Fin h) (hg : 0<h) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (E : Fin p≃(Fin k→Fin g×Bool))
    (token first last : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b))→Bool)
    (mark : Fin (TexOriginalSharedFrameB p (TexFixedArithRaw b))→Fin k→Bool)
    (recordEnd : Fin (TexOriginalSharedFrameB p (TexFixedArithRaw b))→Bool)
    (loB hiB : Fin (TexOriginalSharedFrameB p (TexFixedArithRaw b))→Bool)
    (c : Configuration 3 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (entry : c.state=0)
    (B0 : Int) (m : Nat) (mp : 0<m) (pose : c.headB=B0+Int.ofNat (m+1))
    (Bp : Int) (s e stationN center d : Nat) (positive : 0<s) (left : Bp≤c.headB-2)
    (headerRoom : Bp+Int.ofNat s≤c.headB) (radius : d≤center)
    (rightRoom : Bp+Int.ofNat s+Int.ofNat center+Int.ofNat d≤c.headB-2)
    (np : 0<stationN) (centerFit : center<stationN) (rightStation : center+d<stationN)
    (stationRoom : Bp+Int.ofNat s+Int.ofNat stationN≤c.headB-2) :
    let gr:=texEpochRecordGuidePos hg
    let bp:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=1)
    let low:=fun w : Fin (2*TexSelectedAllocatorFullA p a)=>rulerLowBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hp
      (stationarySlotOld (by decide : 0<2) w)))
    let n:=2*d+1
    let Dleft:=Bp+Int.ofNat s+Int.ofNat center-Int.ofNat d
    let Dhigh:=Dleft+Int.ofNat (2*d)
    (∀ i<e,token (c.tapeB (c.headB+Int.ofNat i))=true ∧ first (c.tapeB (c.headB+Int.ofNat i))=decide (i=0) ∧
      last (c.tapeB (c.headB+Int.ofNat i))=decide (i+1=e)) →
    (e=0→token (c.tapeB c.headB)=false) →
    (∀ i<n,texActualFirstReturnBEndMaterial hd hh hr gr (c.tapeB (c.headB+Int.ofNat e+Int.ofNat i))=(if i+1=n then 1 else 0)) →
    (∀ i<n,low (c.tapeA (c.headA+Int.ofNat i))=decide (i=0)) →
    (∀ z,Bp≤z→z≤c.headB-2→bp (c.tapeB z)=decide (z=Bp)) →
    (∀ i<s,token (c.tapeB (Bp+Int.ofNat i))=true ∧ last (c.tapeB (Bp+Int.ofNat i))=decide (i+1=s)) →
    (∀ i<stationN,recordEnd (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat s+Int.ofNat i)))=decide (i+1=stationN)) →
    (∀ i<stationN,∀ j,mark (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat s+Int.ofNat i))) j=decide (i=center)) →
    ∀ (ownsA ownsB writesA writesB : Int→Prop),
    ownsA c.headA → ownsB c.headB →
    (∀ i<n,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i)) →
    (∀ i≤e,ownsB (c.headB+Int.ofNat i)) →
    (∀ i<n,ownsB (c.headB+Int.ofNat e+Int.ofNat i)) →
    (∀ z,c.headA≤z→z≤c.headA+Int.ofNat (2*d) → ownsA z) →
    (∀ z,Bp≤z→z≤c.headB → ownsB z) →
    (∀ i<stationN,ownsB (Bp+Int.ofNat s+Int.ofNat i) ∧ writesB (Bp+Int.ofNat s+Int.ofNat i)) →
    (∀ i<n,writesB (Dleft+Int.ofNat i)) →
    (∀ i≤2,ownsB (c.headB-Int.ofNat i)) →
    (∀ i<m,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i)) →
    (∀ i<m,ownsB (B0+Int.ofNat i)) →
    (∀ i≤2,ownsB (B0+Int.ofNat (m-1)+Int.ofNat i)) →
    (∀ i<m,loB (stationarySlotOld gr (c.tapeB (B0+Int.ofNat i)))=decide (i=0) ∧ hiB (stationarySlotOld gr (c.tapeB (B0+Int.ofNat i)))=decide (i+1=m)) →
    writesB (c.headB-2) →

    let put:=texActualFirstReturnShortCapPutMaterial hp hw ha hA
    let bits:=fun w : Fin (2*TexSelectedAllocatorFullA p a)=>unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w))
    let lowCap:=fun w=>rulerLowBit (bits w)
    let highCap:=fun w=>rulerHighBit (bits w)
    let cap:=texActualFirstReturnMirroredShortCapTableMaterial G hg put loB hiB lowCap
    let capSeed:=phaseSpliceOldCfg 7 (phaseSpliceOldCfg 2 c)
    let capPaid:=2+m+(m+m+2)
    let capOut:=run cap capSeed capPaid
    let y:=phaseSpliceView (0:Fin 3) capOut
    let stagePaid:=(if e=0 then 1 else e)+n+n
    let destPaid:=((2+((y.headB-2-Bp).toNat+1)+s)+(stationN+(stationN-center)))+(n+n)
    let homePaid:=n+((Dhigh-Bp).toNat+1)+s
    let localPaid:=1+(stagePaid+(if e=0 then 0 else 1+e)+(destPaid+n+homePaid))
    let T:=texActualFirstReturnCue79TableMaterial hk G hg hp hd hh hr E put loB hiB lowCap low bp token first last mark recordEnd
    let seed:=phaseSpliceOldCfg 67 capSeed
    let paid:=capPaid+localPaid
    let out:=run T seed paid
    TexOriginalMeasuredWriteBank T seed paid out ownsA ownsB ∧
    paid=capPaid+(1+(stagePaid+(if e=0 then 0 else 1+e)+((((2+((c.headB-2-Bp).toNat+1)+s)+(stationN+(stationN-center)))+(n+n))+n+homePaid))) ∧
    out.state=(if e=0 then (44:Fin 79) else 78) ∧
    (∀ t<paid,(run T seed t).state≠44 ∧ (run T seed t).state≠78) ∧
    out.headA=c.headA ∧ out.headB=Bp+Int.ofNat s ∧
    (∀ i<n,texActualFirstReturnBDataMaterial hp hd hh hr gr (out.tapeB (Dleft+Int.ofNat i))=
      texActualFirstReturnBDataMaterial hp hd hh hr gr (c.tapeB (c.headB+Int.ofNat e+Int.ofNat i))) ∧
    (∀ i<stationN,∀ j : Fin k,texEpochLaneGuideRead G hg (out.tapeB (Bp+Int.ofNat s+Int.ofNat i)) j.castSucc=decide (i=center)) ∧
    (∀ i<stationN,texEpochLaneGuideRead G hg (out.tapeB (Bp+Int.ofNat s+Int.ofNat i)) (Fin.last k)=false) ∧
    (∀ z,texActualFirstReturnBEndMaterial hd hh hr gr (out.tapeB z)=texActualFirstReturnBEndMaterial hd hh hr gr (c.tapeB z) ∧
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (out.tapeB z)).2=(texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (c.tapeB z)).2 ∧
      bp (out.tapeB z)=bp (c.tapeB z)) ∧
    (∀ z,z≠c.headB-2 → texEpochRecordLeftRead hg (out.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,¬writesB z → out.tapeB z=c.tapeB z) ∧
    (∀ z,z≠c.headB-2 → (∀ i<stationN,z≠Bp+Int.ofNat s+Int.ofNat i) → out.tapeB z=c.tapeB z) ∧
    texEpochMirrorHighMarker G hg (out.tapeB (c.headB-2))=true ∧
    (∀ i<m,lowCap (out.tapeA (c.headA+Int.ofNat i))=decide (i=0) ∧ highCap (out.tapeA (c.headA+Int.ofNat i))=decide (i+1=m)) ∧
    (∀ z,texSelectedAllocatorNavRead hN hw ha hA hp (stationarySlotOld (by decide : 0<2) (out.tapeA z))=
      texSelectedAllocatorNavRead hN hw ha hA hp (stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
      texSelectedStartupDeepA ha0 hN hw ha hA hp (stationarySlotOld (by decide : 0<2) (out.tapeA z))=
      texSelectedStartupDeepA ha0 hN hw ha hA hp (stationarySlotOld (by decide : 0<2) (c.tapeA z))) ∧
    (∀ z,stationarySlotPayload (by decide : 0<2) (out.tapeA z)=stationarySlotPayload (by decide : 0<2) (c.tapeA z)) ∧
    (∀ z,out.tapeA z≠c.tapeA z → writesA z) ∧
    (∀ z,(∀ i<n,z≠Dleft+Int.ofNat i) → stationarySlotOld gr (out.tapeB z)=stationarySlotOld gr (c.tapeB z)) ∧
    (∀ l,texEpochLaneGuideRead G hg (out.tapeB (c.headB-2)) l=decide (l=Fin.last k)) := by
  intro gr bp low n Dleft Dhigh childHeader zeroToken childRecord lowChart guide header endChart markChart ownsA ownsB writesA writesB
    parkA parkB stageLease headerLease recordLease leaseA leaseB stationLease grant approach capLeaseA capLeaseB caller ruler mirrorGrant
    put bits lowCap highCap cap capSeed capPaid capOut y stagePaid destPaid homePaid localPaid T seed paid out
  let localBank:=texActualFirstReturnCueLocalTableMaterial hk G hg hp hd hh hr E bp token first last mark recordEnd low
  let localSeed:=phaseSpliceOldCfg 34 (phaseSpliceOldCfg 30 y)
  let localOut:=run localBank localSeed localPaid
  obtain ⟨capRun,capStop,capA,capB,_capVisits,capKeep,capChart,capGrantA,capRaw,capOutside,capGrantB,capMirror,_capLeft,capGuides,_capCost⟩:=
    texActualFirstReturnMirroredShortCapMeasuredMaterial G hg hp ha0 hN hw ha hA loB hiB c entry B0 m mp pose ownsA ownsB writesA writesB
      approach capLeaseA capLeaseB caller ruler mirrorGrant
  have atA : y.headA=c.headA := capA
  have atB : y.headB=c.headB := capB
  have kept (z : Int) : texActualFirstReturnShortCapProtectedMaterial hp hw ha hA (y.tapeA z)=texActualFirstReturnShortCapProtectedMaterial hp hw ha hA (c.tapeA z) :=
    (capKeep capPaid le_rfl z).1
  have rawHeld (z : Int) : stationarySlotOld gr (y.tapeB z)=stationarySlotOld gr (c.tapeB z) := capRaw capPaid le_rfl z
  have outside (z : Int) (away : z≠c.headB-2) : y.tapeB z=c.tapeB z := capOutside capPaid le_rfl z away
  have beforeHeader : Bp+Int.ofNat s≤c.headB-2 := by
    simp only [Int.ofNat_eq_natCast] at stationRoom ⊢
    omega
  obtain ⟨newChild,newZero,newRecord,newLow,newGuide,newHeader,newEnd,newMark⟩:=
    texActualFirstReturnMirroredCapChartsMaterial hg h0 hc hb hp hB hN hw ha hA hd hh hr token first last mark recordEnd
      c y Bp s e n stationN center atA atB beforeHeader kept rawHeld outside childHeader zeroToken childRecord lowChart guide header endChart markChart
  have localParkA : ownsA y.headA := by rw [atA]; exact parkA
  have localParkB : ownsB y.headB := by rw [atB]; exact parkB
  have localGrantA (i : Nat) (hi : i<n) : ownsA (y.headA+Int.ofNat i) ∧ writesA (y.headA+Int.ofNat i) := by rw [atA]; exact stageLease i hi
  have localHeaderLease (i : Nat) (hi : i≤e) : ownsB (y.headB+Int.ofNat i) := by rw [atB]; exact headerLease i hi
  have localRecordLease (i : Nat) (hi : i<n) : ownsB (y.headB+Int.ofNat e+Int.ofNat i) := by rw [atB]; exact recordLease i hi
  have localLeaseA (z : Int) (lo : y.headA≤z) (hi : z≤y.headA+Int.ofNat (2*d)) : ownsA z := by
    rw [atA] at lo hi
    exact leaseA z lo hi
  have localLeaseB (z : Int) (lo : Bp≤z) (hi : z≤y.headB) : ownsB z := by
    rw [atB] at hi
    exact leaseB z lo hi
  have left' : Bp≤y.headB-2 := by rw [atB]; exact left
  have room' : Bp+Int.ofNat s≤y.headB := by rw [atB]; exact headerRoom
  have right' : Bp+Int.ofNat s+Int.ofNat center+Int.ofNat d≤y.headB-2 := by rw [atB]; exact rightRoom
  obtain ⟨localRun,localStop,localEarly,localA,localB,localData,localCues,localExtra,localFields,localGrantB,localExterior,localAFields,localOuter,localWriteA,localShort,localRawExterior⟩:=
    texActualFirstReturnCueLocalBankRawExteriorMeasuredMaterial hk G hg h0 hc hb hp hB ha0 hN hw ha hA hd hh hr E token first last mark recordEnd
      y rfl Bp s e stationN center d positive left' room' radius right' np centerFit rightStation
      newChild newZero newRecord newLow newGuide newHeader newEnd newMark ownsA ownsB writesA writesB localParkA localParkB
      localGrantA localHeaderLease localRecordLease localLeaseA localLeaseB stationLease grant
  have actual : TexOriginalMeasuredWriteBank localBank (phaseSpliceView (0:Fin 67) capOut) localPaid localOut ownsA ownsB := localRun
  have actualEarly (t : Nat) (ht : t<localPaid) :
      (run localBank (phaseSpliceView (0:Fin 67) capOut) t).state≠32 ∧ (run localBank (phaseSpliceView (0:Fin 67) capOut) t).state≠66 :=
    localEarly t ht
  have positiveLocal : 0<localPaid := by
    change 0<1+_
    exact (Nat.zero_lt_succ 0).trans_le (Nat.le_add_right 1 _)
  obtain ⟨whole,early⟩:=texActualFirstReturnCue79MeasuredJoinMaterial cap localBank capSeed capOut localOut capPaid localPaid positiveLocal ownsA ownsB
    capStop capRun actual actualEarly
  have joined : TexOriginalMeasuredWriteBank T seed paid (phaseSpliceNewCfg 12 localOut) ownsA ownsB := whole
  have endpoint : out=phaseSpliceNewCfg 12 localOut := joined.atStop
  have localState : localOut.state=(if e=0 then (32:Fin 67) else 66) := localStop
  have tapeA : out.tapeA=localOut.tapeA := congrArg Configuration.tapeA endpoint
  have tapeB : out.tapeB=localOut.tapeB := congrArg Configuration.tapeB endpoint
  have markerHere : (∀ i<stationN,c.headB-2≠Bp+Int.ofNat s+Int.ofNat i) := by
    intro i hi
    simp only [Int.ofNat_eq_natCast] at stationRoom ⊢
    omega
  refine ⟨endpoint.symm ▸ joined,?_,?_,early,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold paid localPaid destPaid
    rw [atB]
  · rw [endpoint]
    change phaseSpliceNewMode 12 localOut.state=_
    rw [localState]
    by_cases ez : e=0
    · simp only [ite_eq_left ez]
      rfl
    · simp only [ite_eq_right ez]
      rfl
  · rw [endpoint]
    exact localA.trans atA
  · rw [endpoint]
    exact localB
  · intro i hi
    rw [tapeB]
    have eq : texActualFirstReturnBDataMaterial hp hd hh hr gr (localOut.tapeB (Dleft+Int.ofNat i))=
        texActualFirstReturnBDataMaterial hp hd hh hr gr (y.tapeB (y.headB+Int.ofNat e+Int.ofNat i)) := localData i hi
    have away : c.headB+Int.ofNat e+Int.ofNat i≠c.headB-2 := by
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [eq,atB,outside _ away]
  · intro i hi j
    rw [tapeB]
    exact localCues i hi j
  · intro i hi
    rw [tapeB]
    exact localExtra i hi
  · intro z
    rw [tapeB]
    have fields : texEpochRecordLeftRead hg (localOut.tapeB z)=texEpochRecordLeftRead hg (y.tapeB z) ∧
        texActualFirstReturnBEndMaterial hd hh hr gr (localOut.tapeB z)=texActualFirstReturnBEndMaterial hd hh hr gr (y.tapeB z) ∧
        (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (localOut.tapeB z)).2=(texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (y.tapeB z)).2 ∧
        bp (localOut.tapeB z)=bp (y.tapeB z) := localFields z
    refine ⟨fields.2.1.trans ?_,fields.2.2.1.trans ?_,fields.2.2.2.trans ?_⟩
    · unfold texActualFirstReturnBEndMaterial texActualFirstReturnBRecordBodyMaterial
      rw [rawHeld z]
    · unfold texActualSharedUnitStationaryObserverMaterial
      dsimp only
      rw [rawHeld z]
    · unfold bp texRefinedActualFullBpRead
      rw [rawHeld z]
  · intro z away
    rw [tapeB]
    have eq : texEpochRecordLeftRead hg (localOut.tapeB z)=texEpochRecordLeftRead hg (y.tapeB z) := (localFields z).1
    rw [eq,outside z away]
  · intro z no
    rw [tapeB]
    have eq : localOut.tapeB z=y.tapeB z := localGrantB z no
    rw [eq]
    by_contra bad
    exact no (capGrantB capPaid le_rfl z bad)
  · intro z off outRange
    rw [tapeB]
    exact (localExterior z outRange).trans (outside z off)
  · rw [tapeB]
    have eq : localOut.tapeB (c.headB-2)=y.tapeB (c.headB-2) := localExterior _ markerHere
    rw [eq]
    exact capMirror
  · intro i hi
    rw [tapeA]
    have eq : texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) (localOut.tapeA (c.headA+Int.ofNat i)))=
        texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) (y.tapeA (c.headA+Int.ofNat i))) := localShort _
    have lo : lowCap (localOut.tapeA (c.headA+Int.ofNat i))=lowCap (y.tapeA (c.headA+Int.ofNat i)) :=
      congrArg (fun w=>rulerLowBit (unitRulerBits w)) eq
    have high : highCap (localOut.tapeA (c.headA+Int.ofNat i))=highCap (y.tapeA (c.headA+Int.ofNat i)) :=
      congrArg (fun w=>rulerHighBit (unitRulerBits w)) eq
    rw [lo,high]
    exact capChart i hi
  · intro z
    rw [tapeA]
    have fields := localAFields z
    have kfields:=texActualFirstReturnShortCapProtectedFieldsMaterial hp hN hw ha hA _ _ (kept z)
    exact ⟨fields.1.trans kfields.2.2.2,fields.2.trans (capKeep capPaid le_rfl z).2⟩
  · intro z
    rw [tapeA]
    exact (localOuter z).trans (texActualFirstReturnShortCapProtectedFieldsMaterial hp hN hw ha hA _ _ (kept z)).1
  · intro z diff
    rw [tapeA] at diff
    by_cases same : localOut.tapeA z=y.tapeA z
    · exact capGrantA z (fun eq=>diff (same.trans eq))
    · exact localWriteA z same

  · intro z off
    rw [tapeB]
    exact (localRawExterior z off).trans (rawHeld z)
  · intro l
    rw [tapeB]
    have eq : localOut.tapeB (c.headB-2)=y.tapeB (c.headB-2) := localExterior _ markerHere
    rw [eq]
    exact capGuides l

end TwoTapes.Physical.Preparation
