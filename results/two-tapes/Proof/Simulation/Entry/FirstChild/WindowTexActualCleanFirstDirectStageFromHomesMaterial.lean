module
public import WindowTexOriginalActualLateDirectNextEntryStages
public import WindowTexActualMirrorTerminalConsumeMeasuredMaterial
public import WindowTexActualCleanFirstDirectInitialStageBankMaterial
public import WindowTexOriginalRetainedActualSlot1AndRightGuide
public import WindowTexOriginalActualCarrierDirectEndpointWholeSlotStages
public import WindowTexOriginalActualEndpointViewOldFactors
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual INITIAL staging from reached A1/h, with mirror-high physically
found and the real original cap/stationary data stage thereafter. The
remaining high seek is precisely one cell, not a false counter width.
All stationary logical payload marks refer to the initial raw record,
whose full startup custody is proved separately. -/
theorem texActualCleanFirstDirectStageFromHomesMaterial {p h b k g d ar : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p ≃ TexOriginalLogicalRecord k g) (kp : 0<k) (hg : 0<d) (gr : 0<TexEpochRecordGuideSize d)
    (F : TexSlotCounterLens (TexEpochRecordGuideSize d*TexOriginalSharedFrameB p b) ar)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize d*TexOriginalSharedFrameB p b))
    (entry : c.state=0)
    (Aj Bp Bc B0 : Int) (m s L : Nat)
    (mp : 0<m) (sp : 0<s)
    (atA : c.headA=Aj) (atB : c.headB=Bp)
    (D : (Fin (k+1)→Bool)≃Fin d)
    (mirrorChart : ∀ z,Bp≤z → z≤Bc-2 → texEpochMirrorHighMarker D hg (c.tapeB z)=decide (z=Bc-2))
    (hiConsume : ∀ w,F.hi (texEpochTemporaryMirrorConsumeMaterial D hg w)=F.hi w)
    (arithHighSeen : F.hi (c.tapeB (Bc-2))=true)
    (shortHigh : B0+Int.ofNat (m-1)=Bc-2)
    (shortLoB shortHiB : Fin ar → Bool)
    (shortConsume : ∀ w,
      shortLoB (F.oldWord (texEpochTemporaryMirrorConsumeMaterial D hg w))=shortLoB (F.oldWord w) ∧
      shortHiB (F.oldWord (texEpochTemporaryMirrorConsumeMaterial D hg w))=shortHiB (F.oldWord w))
    (shortChart : ∀ i<m,let w:=F.oldWord (c.tapeB (B0+Int.ofNat i))
      shortLoB w=decide (i=0) ∧ shortHiB w=decide (i+1=m))
    (center : Fin k → Nat) (left : ∀ j,2*m≤center j) (right : ∀ j,center j+2*m≤4*L)
    (shortLo shortHi slotLo : Fin (2*TexChildHeaderAlphabet h) → Bool)
    (home headerLast : Fin (TexOriginalSharedFrameB p b) → Bool)
    (bSpan : Bp≤Bc-2)
    (homeCorridor : ∀ z,Bp≤z → z≤Bc-2 → home (stationarySlotOld gr (c.tapeB z))=decide (z=Bp))
    (homeChart : ∀ i≤s+4*L,home (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat i)))=decide (i=0))
    (header : ∀ i<s,headerLast (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat i)))=decide (i+1=s))
    (loChart : ∀ i<m,shortLo (stationaryTaggedSlotOld hp
      (texOriginalDirectOldAFieldOrder hp (stationarySlotOld (by decide : 0<2)
        (c.tapeA (Aj+Int.ofNat i)))))=decide (i=0))
    (hiChart : ∀ i<m,shortHi (stationaryTaggedSlotOld hp
      (texOriginalDirectOldAFieldOrder hp (stationarySlotOld (by decide : 0<2)
        (c.tapeA (Aj+Int.ofNat i)))))=decide (i+1=m))
    (slotGuide : ∀ z,Aj≤z → z≤Aj+Int.ofNat (4*m) → slotLo
      (stationaryTaggedSlotOld hp (texOriginalDirectOldAFieldOrder hp
        (stationarySlotOld (by decide : 0<2) (c.tapeA z))))=decide (z=Aj))
    (marked : ∀ j i,i≤4*L → (texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld gr (c.tapeB ((Bp+Int.ofNat s)+Int.ofNat i))) j).2=decide (i=center j))
    (ownsA ownsB writeA : Int → Prop)
    (slot : ∀ i≤4*m,ownsA (Aj+Int.ofNat i) ∧ writeA (Aj+Int.ofNat i))
    (shortLease : ∀ i<m,ownsB (B0+Int.ofNat i))
    (homeLease : ∀ z,Bp≤z → z≤Bc-2 → ownsB z)
    (readLease : ∀ i≤s,ownsB (Bp+Int.ofNat i))
    (bLease : ∀ i≤s+4*L,ownsB (Bp+Int.ofNat i)) :
    let cleanB:=overwrite c.tapeB (Bc-2) (texEpochTemporaryMirrorConsumeMaterial D hg (c.tapeB (Bc-2)))
    let x : Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize d*TexOriginalSharedFrameB p b):=⟨0,c.tapeA,cleanB,Aj,Bc-2⟩
    let u := 1
    let old := stationarySlotOld (h:=TexOriginalDirectDonorA p h) (by decide : 0<2)
    let clear := fun w=>stationarySlotWord (0:Fin 2) (old w)
    let mark := fun w=>stationarySlotWord (1:Fin 2) (old w)
    let _read := fun (w : Fin (2*TexOriginalDirectDonorA p h))=>decide (stationarySlotPayload (by decide : 0<2) w=(1:Fin 2))
    let oldLow := fun w=>slotLo (stationaryTaggedSlotOld hp (texOriginalDirectOldAFieldOrder hp w))
    let low := fun w=>oldLow (old w)
    let bHome := fun w=>home (stationarySlotOld gr w)
    let bLast := fun w=>headerLast (stationarySlotOld gr w)
    let seek := texOriginalSiblingCounterHighSeek (a:=2*TexOriginalDirectDonorA p h) F.hi
    let nav := texSlotKNavTable 4 (fun x _ _=>clear x) (fun w=>shortLoB (F.oldWord w)) (fun w=>shortHiB (F.oldWord w))
    let finish := texOriginalDirectFinishFreshRecordHigh (b:=TexEpochRecordGuideSize d*TexOriginalSharedFrameB p b) mark
    let author := phaseSpliceTable nav finish (4:Fin 5) (0:Fin 3)
    let T := phaseSpliceTable seek author (1:Fin 2) (phaseSpliceOldMode 3 (0:Fin 5))
    let prepared := phaseSpliceNewMode 2 (phaseSpliceNewMode 5 (2:Fin 3))
    let rewind := texOriginalWritebackParkedALeftTable (b:=TexEpochRecordGuideSize d*TexOriginalSharedFrameB p b) low
    let parent := texDirectSuffixStationaryInletTable (a:=2*TexOriginalDirectDonorA p h) bHome bLast
    let inlet := phaseSpliceTable rewind parent (1:Fin 2) (0:Fin 3)
    let S := phaseSpliceTable T inlet prepared (phaseSpliceOldMode 3 (0:Fin 2))
    let seed := phaseSpliceOldCfg 5 (phaseSpliceOldCfg 8 x)
    let cut := (u+(4*m+2))+((4*m+1)+((Bc-2-Bp).toNat+1+s))
    let done := phaseSpliceNewMode 10 (phaseSpliceNewMode 2 (2:Fin 3))
    let y := run S seed cut
    let view := texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
    let lane := fun j : Fin k=>texActualDirectSuffixThreePredicateLaneCycleTable
      (fun w=>(texSharedWindowLaneWord hp hd hh hr E w j).2)
      (fun x=>shortLo (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld x)))
      (fun x=>shortHi (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld x)))
      (fun x=>slotLo (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld x)))
      (texOriginalDirectEndpointSelectedStageTable hp hd hh hr E j) home headerLast
    let bank := texOriginalFixedGuidePlaneOldTable gr (texOriginalDirectAViewTable view (texOriginalFailedDirectSerialTable lane))
    let z0 : Configuration 6 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize d*TexOriginalSharedFrameB p b) :=
      phaseSpliceView (5:Fin 6) y
    let localSeed := texOriginalFailedDirectSerialCfg (⟨0,kp⟩:Fin k) (texOriginalDirectSuffixSourceCfg z0)
    let stageStart := localSeed.state
    let _V := phaseSpliceTable S bank done stageStart
    let _near:=texActualMirrorTerminalConsumeSeekMaterial (a:=2*TexOriginalDirectDonorA p h) (b:=TexOriginalSharedFrameB p b) D hg
    let _startV:=phaseSpliceOldMode (11*k+1) (phaseSpliceOldMode 5 (phaseSpliceOldMode 8 (0:Fin 2)))
    let U:=texActualCleanFirstDirectInitialStageBankMaterial hp hd hh hr E kp hg gr F D
      shortLoB shortHiB shortLo shortHi slotLo home headerLast
    let R:=run U (phaseSpliceOldCfg (15+(11*k+1)) c)
    let len:=((Bc-2)-Bp).toNat+1
    let n := 4*m+1
    let bill := fun j : Fin k=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let total := (List.ofFn bill).sum
    let out := R (len+(cut+total))
    let exit := phaseSpliceNewMode 2 (phaseSpliceNewMode 15 (Fin.last (11*k)))
    (∀ t<len+(cut+total),(R t).state≠exit) ∧
    out.state=exit ∧ out.headA=Aj ∧ out.headB=Bp+Int.ofNat s ∧ out.tapeB=cleanB ∧
    (∀ z,z≠Bc-2 → out.tapeB z=c.tapeB z) ∧
    (∀ z,stationarySlotOld gr (out.tapeB z)=stationarySlotOld gr (c.tapeB z)) ∧
    (∀ z,∀ j,j≠Fin.last k → texEpochLaneGuideRead D hg (out.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    texEpochRecordLeftRead hg (out.tapeB (Bc-2))=false ∧
    texEpochLaneGuideRead D hg (out.tapeB (Bc-2)) (Fin.last k)=false ∧
    texEpochMirrorHighMarker D hg (out.tapeB (Bc-2))=false ∧
    (∀ j i,i<n → E (stationaryTaggedSlotData hp (texOriginalDirectEndpointOld (view (out.tapeA (Aj+Int.ofNat i))))) j=
      texSharedWindowLaneWord hp hd hh hr E
        (stationarySlotOld gr (c.tapeB ((Bp+Int.ofNat s)+Int.ofNat (center j-2*m+i)))) j) ∧
    (∀ z,stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (view (out.tapeA z)))=
      stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (view (c.tapeA z)))) ∧
    (∀ i<n,stationarySlotPayload (by decide : 0<2) (out.tapeA (Aj+Int.ofNat i))=(if i+1=n then 1 else 0)) ∧
    ∀ t≤len+(cut+total),ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro cleanB x u old clear mark read oldLow low bHome bLast seek nav finish author T prepared rewind parent inlet S seed cut done y
    view lane bank z0 localSeed stageStart V near startV U R len n bill total out exit
  have parked : ownsA c.headA := by
    rw [atA]
    have held := (slot 0 (Nat.zero_le _)).1
    change ownsA (Aj+0) at held
    rw [Int.add_zero] at held
    exact held
  have nearMeasured:=texActualMirrorTerminalConsumeMeasuredMaterial D hg c entry (Bc-2) (atB.symm ▸ bSpan)
    (by rw [atB]; exact mirrorChart) ownsA ownsB parked (by rw [atB]; exact homeLease)
  rw [atB] at nearMeasured
  obtain ⟨_,nearFirst,nearEnd,nearVisits,otherB,rawHeld,laneHeld,leftFalse,lastFalse,mirrorFalse⟩:=nearMeasured
  have cleanEq : (run near c len).tapeB=x.tapeB := by
    have held:=congrArg Configuration.tapeB nearEnd
    change (run near c len).tapeB=cleanB at held
    exact held
  have rawHeld' (z : Int) : stationarySlotOld gr (x.tapeB z)=stationarySlotOld gr (c.tapeB z) := by
    rw [←cleanEq]
    exact rawHeld z
  have oneChart (i : Nat) (hi : i<1) : F.hi (x.tapeB (Bc-2+Int.ofNat i))=decide (i+1=1) := by
    have h:i=0 := by omega
    subst i
    change F.hi (cleanB (Bc-2+Int.ofNat 0))=decide ((0:Nat)+1=1)
    simp only [Int.natCast_zero,Int.ofNat_eq_natCast,Int.add_zero]
    change F.hi (overwrite c.tapeB (Bc-2) (texEpochTemporaryMirrorConsumeMaterial D hg (c.tapeB (Bc-2))) (Bc-2))=true
    rw [overwrite,ite_eq_left rfl,hiConsume]
    exact arithHighSeen
  have readHeld (z : Int) :
      shortLoB (F.oldWord (x.tapeB z))=shortLoB (F.oldWord (c.tapeB z)) ∧
      shortHiB (F.oldWord (x.tapeB z))=shortHiB (F.oldWord (c.tapeB z)) := by
    change shortLoB (F.oldWord (cleanB z))=shortLoB (F.oldWord (c.tapeB z)) ∧
      shortHiB (F.oldWord (cleanB z))=shortHiB (F.oldWord (c.tapeB z))
    unfold cleanB overwrite
    by_cases hit : z=Bc-2
    · subst z
      rw [ite_eq_left rfl]
      exact shortConsume _
    · rw [ite_eq_right hit]
      exact ⟨rfl,rfl⟩
  have cleanShort : ∀ i<m,let w:=F.oldWord (x.tapeB (B0+Int.ofNat i))
      shortLoB w=decide (i=0) ∧ shortHiB w=decide (i+1=m) := by
    intro i hi
    exact ⟨(readHeld _).1.trans (shortChart i hi).1,(readHeld _).2.trans (shortChart i hi).2⟩
  have cleanCorridor : ∀ z,Bp≤z → z≤Bc-2 → home (stationarySlotOld gr (x.tapeB z))=decide (z=Bp) := by
    intro z lo hi
    rw [rawHeld']
    exact homeCorridor z lo hi
  have cleanHome : ∀ i≤s+4*L,home (stationarySlotOld gr (x.tapeB (Bp+Int.ofNat i)))=decide (i=0) := by
    intro i hi
    rw [rawHeld']
    exact homeChart i hi
  have cleanHeader : ∀ i<s,headerLast (stationarySlotOld gr (x.tapeB (Bp+Int.ofNat i)))=decide (i+1=s) := by
    intro i hi
    rw [rawHeld']
    exact header i hi
  have cleanMarked : ∀ j i,i≤4*L → (texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld gr (x.tapeB ((Bp+Int.ofNat s)+Int.ofNat i))) j).2=decide (i=center j) := by
    intro j i hi
    rw [rawHeld']
    exact marked j i hi
  have oneLease (i : Nat) (hi : i<1) : ownsB (Bc-2+Int.ofNat i) := by
    have h:i=0 := by omega
    subst i
    simpa using homeLease (Bc-2) bSpan le_rfl
  obtain ⟨earlier,hit,ha,hb,Bheld,columns,oldHeld,ends,visits⟩:=
    texOriginalActualLateDirectNextEntryStages hp hd hh hr E kp gr F x rfl Aj Bp Bc (Bc-2) B0
      1 m s L (by decide) mp sp rfl rfl (by simp) shortHigh oneChart shortLoB shortHiB cleanShort
      center left right shortLo shortHi slotLo home headerLast bSpan cleanCorridor cleanHome cleanHeader
      loChart hiChart slotGuide cleanMarked ownsA ownsB writeA slot oneLease shortLease homeLease readLease bLease
  have localFirst : ∀ t<cut+total,(run V (phaseSpliceOldCfg (11*k+1) seed) t).state≠
      phaseSpliceNewMode 15 (Fin.last (11*k)) := earlier
  have localVisits : ∀ t≤cut+total,ownsA (run V (phaseSpliceOldCfg (11*k+1) seed) t).headA ∧
      ownsB (run V (phaseSpliceOldCfg (11*k+1) seed) t).headB := visits
  have uEq : U=phaseSpliceTable near V (1:Fin 2) startV := rfl
  obtain ⟨preOld,post⟩:=runPhaseSpliceAtFirst near V (1:Fin 2) startV c len
    (congrArg Configuration.state nearEnd) nearFirst
  have pre (t : Nat) (ht : t≤len) : R t=phaseSpliceOldCfg (15+(11*k+1)) (run near c t) := by
    change run U (phaseSpliceOldCfg (15+(11*k+1)) c) t=_
    rw [uEq]
    exact preOld t ht
  have init : phaseSpliceView startV (run near c len)=phaseSpliceOldCfg (11*k+1) seed := by
    rw [nearEnd,atA]
    rfl
  have after (i : Nat) (hi : 0<i) : R (len+i)=phaseSpliceNewCfg 2 (run V (phaseSpliceOldCfg (11*k+1) seed) i) := by
    have h:=post (i-1)
    rw [show i-1+1=i by omega,init] at h
    change run U (phaseSpliceOldCfg (15+(11*k+1)) c) (len+i)=_
    rw [uEq]
    exact h
  have positiveTime : 0<cut+total := by dsimp [cut,u]; omega
  have endRun : out=phaseSpliceNewCfg 2 (run V (phaseSpliceOldCfg (11*k+1) seed) (cut+total)) :=
    after _ positiveTime
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t cap bad
    by_cases h:t≤len
    · rw [pre t h] at bad
      have value:=congrArg Fin.val bad
      change (run near c t).state.val=2+(15+11*k) at value
      have fit:=(run near c t).state.isLt
      omega
    · let i:=t-len
      have time:len+i=t := by dsimp [i]; omega
      have q:=after i (by dsimp [i]; omega)
      rw [time] at q
      rw [q] at bad
      have icap : i<cut+total := by dsimp [i]; omega
      exact localFirst i icap (Fin.ext (Nat.add_left_cancel (congrArg Fin.val bad)))
  · rw [endRun]
    exact congrArg (phaseSpliceNewMode 2) hit
  · rw [endRun]; exact ha
  · rw [endRun]; exact hb
  · rw [endRun]; exact Bheld
  · intro z hz
    have finalB : out.tapeB=x.tapeB := by rw [endRun]; exact Bheld
    rw [finalB,←cleanEq]
    exact otherB z hz
  · intro z
    have finalB : out.tapeB=x.tapeB := by rw [endRun]; exact Bheld
    rw [finalB]
    exact rawHeld' z
  · intro z j hj
    have finalB : out.tapeB=x.tapeB := by rw [endRun]; exact Bheld
    rw [finalB,←cleanEq]
    exact laneHeld z j hj
  · have finalB : out.tapeB=x.tapeB := by rw [endRun]; exact Bheld
    rw [finalB,←cleanEq]
    exact leftFalse
  · have finalB : out.tapeB=x.tapeB := by rw [endRun]; exact Bheld
    rw [finalB,←cleanEq]
    exact lastFalse
  · have finalB : out.tapeB=x.tapeB := by rw [endRun]; exact Bheld
    rw [finalB,←cleanEq]
    exact mirrorFalse
  · intro j i hi
    rw [endRun]
    have col:=columns j i hi
    rw [rawHeld'] at col
    exact col
  · intro z
    rw [endRun]; exact oldHeld z
  · intro i hi
    rw [endRun]; exact ends i hi
  · intro t cap
    by_cases h:t≤len
    · rw [pre t h]
      exact nearVisits t h
    · let i:=t-len
      have time:len+i=t := by dsimp [i]; omega
      have q:=after i (by dsimp [i]; omega)
      rw [time] at q
      rw [q]
      have icap : i≤cut+total := by dsimp [i]; omega
      exact localVisits i icap

end TwoTapes.Physical.Preparation
