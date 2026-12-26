module
public import WindowTexActualFirstStartupSentinelModesNeverReturnedMaterial
public import WindowTexActualSelectedFixedR6SentinelMarkedHomePaidMaterialAndNonreturn
public import WindowTexActualSelectedFixedR6RightCornerPaidMaterialAndNonreturn
public import WindowTexActualQuietPhysicalWorkConcatMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Actual reached allocator producer through the physically authored
reverse allocated-slot marker and actual B right-corner handoff.
The home and H components are the same selected fixed S/P and
same real measured intermediate tape, not independently chosen
states. The only charts here are those already present at the
reached producer, supplied by the measured startup. The actual outer A
marker survives H without changing the inner A or B tapes. All physical
visits and quiet Work reports are from the same literal concatenated run. -/
theorem texActualSelectedFixedR6MarkedHomeCornerPaidMaterialAndNonreturn
    {q a rA p b h k g opening closing : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hrA : 0<rA)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hB : 0<TexFixedArithRaw b) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))(hg : 0<h)
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (enc : Fin p≃(Fin k→Fin g×Bool))
    (old : Table q (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (full : Table W.startupModes (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (allocatorStop : Fin W.startupModes)
    (B : Table (2+(4*(W.blocks+2)+16)+3) (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (ingressEntry : Fin (texActualR6CoreRangeWidthMaterial W 14))
    (direct suffix : Fin (texActualR6CoreExtraMaterial W)→Fin (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))→
      Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b))→
      Instruction (q+texActualR6CoreExtraMaterial W) (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
        (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (repaintStart : Fin (3+(W.slotFactor+11)+3)) (movingEntry : Fin W.movingCopy)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)) opening closing)
    (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
    (blank : Fin g) (blankWord : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (ordinal coin cursor slots width m K : Nat) (slotsPos : 0<slots) (widthPos : 0<width) (mp : 0<m)
    (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (A1 B0 Bc : Int)
    (c : Configuration ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing+1)
      (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (ownsA ownsB : Int→Prop)
    (park : ownsB c.headB)
    (atA : c.headA=A1+Int.ofNat (slots*width-1))
    (lease : ∀ i<slots*width,ownsA (A1+Int.ofNat i))
    (atB : c.headB=texSlotKNavAnchor B0 m K)
    (align : B0+Int.ofNat (m-1)=Bc-2)
    (grant : ∀ z,B0≤z→z≤Bc-1→ ownsB z) :
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    let D:=TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    let home:=texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hrA
    let low:=texActualSelectedStartupSlotLowMaterial hN hw ha hA hrA
    let high:=fun w : Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hrA (stationarySlotOld (by decide : 0<2) w)))
    let oldA:=texActualParkedASeekMaterial (b:=D) (fun w : Fin A=>home (stationarySlotOld (by decide : 0<2) w)) .reverse
    let gr:=texEpochRecordGuidePos hg
    let highB:=fun w : Fin D=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let H:=texRefinedActualPostAllocatorRightCornerTable (a:=A) highB
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec hA hrA hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(enc d l).1,fun d l=>(enc d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let token:=fun w=>U.token (U.keepB w)
    let put:=texActualSharedUnitPutMaterial hp hd hh hr gr enc
    let unit:=texActualEpochFixedUnitBankMaterial (a:=A) blank read put
    let launch:=texActualEpochFixedUnitLaunchMaterial blankWord
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let cmode:=fun i : Fin 3=>lift (texActualR6CoreModeMaterial q W 0 (texActualR6StartupRightCornerLocalModeMaterial W i))
    let zero:=lift (texActualR6ZeroModeMaterial q W)
    let returned:=lift (texActualR6ReturnedModeMaterial q W)
    let code:=@texActualLaneGuideCallerCode (TexEpochRecordGuideSize h)
      (TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) gr
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let S:=texActualEpochSentinelTableMaterial core code token T (texActualR6PeekModeMaterial q W)
      rootEntry (texActualR6ZeroModeMaterial q W) prod live done home low
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let len:=slots*width
    let paid:=(if K%2=0 then 1 else m)+1
    let R:=run S c
    let wrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x (0:Fin 1) ordinal coin cursor latch
    c.state=Fin.castSucc prod →
    (∀ i<len,home (stationarySlotOld (by decide : 0<2) (c.tapeA (A1+Int.ofNat i)))=decide (i=0)) →
    (∀ j<slots,∀ t<width,low (stationarySlotOld (by decide : 0<2) (c.tapeA (A1+Int.ofNat (j*width+t))))=decide (t=0)) →
    (∀ i<m,highB (c.tapeB (B0+Int.ofNat i))=decide (i+1=m)) →
    let out:=R (len+paid)
    0<paid ∧ paid≤m+1 ∧
    out.state=cmode 2 ∧ out.headA=A1 ∧ out.headB=Bc-1 ∧
    (∀ t≤len+paid,(∀ z,stationarySlotOld (by decide : 0<2) ((R t).tapeA z)=stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
      (R t).tapeB=c.tapeB ∧ ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ i<len,stationarySlotPayload (by decide : 0<2) (out.tapeA (c.headA-Int.ofNat i))=
      if i=width-1 then (1:Fin 2) else 0) ∧
    (∀ t≤len+paid,∀ z,(∀ i<len,z≠c.headA-Int.ofNat i)→(R t).tapeA z=c.tapeA z) ∧
    (∀ t≤len+paid,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap c)=
      some (wrap (R t),texTwoTapeOriginalQuietReports R cursor ordinal 0 t)) ∧
    (∀ t≤len+paid,(R t).state≠returned) := by
  intro E A D Q home low high oldA gr highB H raw base U V read token put unit launch core lift cmode zero returned code
    prod live done S P len paid R wrap atProducer homeChart tiles shortChart out
  have measuredHome:=texActualSelectedFixedR6SentinelMarkedHomePaidMaterialAndNonreturn W ha0 hN hw ha hA hrA hb hB hp
    hd hh hr hg hinner enc old full allocatorStop H B ingressEntry direct suffix repaintStart movingEntry
    T rootEntry blank blankWord source coins ordinal coin cursor slots width slotsPos widthPos latch A1 c
    ownsA ownsB park atA lease atProducer homeChart tiles
  obtain ⟨homeMode,homeA,homeB,homeFields,marker,exterior,homeWork,homeSafe⟩:=measuredHome
  let mid:=R len
  have homeBExact : mid.tapeB=c.tapeB := (homeFields len (Nat.le_refl _)).2.1
  have parkA : ownsA mid.headA := (homeFields len (Nat.le_refl _)).2.2.1
  have atMidB : mid.headB=texSlotKNavAnchor B0 m K := homeB.trans atB
  have midShort : ∀ i<m,highB (mid.tapeB (B0+Int.ofNat i))=decide (i+1=m) := by
    intro i hi
    rw [homeBExact]
    exact shortChart i hi
  have corner:=texActualSelectedFixedR6RightCornerPaidMaterialAndNonreturn W ha0 hN hw ha hA hrA hb hB hp hd hh hr hg
    hinner enc old full allocatorStop B ingressEntry direct suffix repaintStart movingEntry T rootEntry blank blankWord
    source coins ordinal coin cursor m K mp latch B0 Bc mid ownsA ownsB parkA atMidB align grant homeMode midShort
  obtain ⟨paidPos,paidBound,_mounted,cornerMode,cornerA,cornerB,cornerFields,cornerWork,cornerSafe⟩:=corner
  let C:=run S mid
  have runAdd (t : Nat) : R (len+t)=C t := texActualPhysicalRunAddMaterial S c len t
  have outEq : out=C paid := runAdd paid
  have finalA : out.headA=A1 := by
    rw [outEq]
    exact cornerA.trans homeA
  have finalB : out.headB=Bc-1 := by
    rw [outEq]
    exact cornerB
  have finalMode : out.state=cmode 2 := by
    rw [outEq]
    exact cornerMode
  have joinedFields (t : Nat) (ht:t≤len+paid) :
      (∀ z,stationarySlotOld (by decide : 0<2) ((R t).tapeA z)=stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
      (R t).tapeB=c.tapeB ∧ ownsA (R t).headA ∧ ownsB (R t).headB := by
    by_cases small:t≤len
    · exact homeFields t small
    · let i:=t-len
      have iFit:i≤paid := by dsimp [i]; omega
      have date:len+i=t := by dsimp [i]; omega
      have eq : R t=C i := by rw [←date]; exact runAdd i
      obtain ⟨aEq,bEq,ownA,ownB⟩:=cornerFields i iFit
      rw [eq]
      refine ⟨?_,bEq.trans homeBExact,ownA,ownB⟩
      intro z
      rw [aEq]
      exact (homeFields len (Nat.le_refl _)).1 z
  have work:=texActualQuietPhysicalWorkConcatEveryPrefixMaterial S c (originalPaperPreDriver P) source coins
    wrap cursor ordinal len paid homeWork cornerWork
  have nonreturn : ∀ t≤len+paid,(R t).state≠returned:=by
    intro t ht
    by_cases small:t≤len
    · exact homeSafe t small
    · let i:=t-len
      have iFit:i≤paid :=by dsimp [i]; omega
      have date:len+i=t :=by dsimp [i]; omega
      rw [←date,runAdd]
      exact cornerSafe i iFit
  refine ⟨paidPos,paidBound,finalMode,finalA,finalB,joinedFields,?_,?_,work,nonreturn⟩
  · intro i hi
    rw [outEq]
    have eq : (C paid).tapeA=mid.tapeA := (cornerFields paid (Nat.le_refl _)).1
    rw [eq]
    exact marker len (Nat.le_refl _) i hi
  · intro t ht z outside
    by_cases small:t≤len
    · exact exterior t small z (fun i hi=>outside i (Nat.lt_of_lt_of_le hi small))
    · let i:=t-len
      have iFit:i≤paid := by dsimp [i]; omega
      have date:len+i=t := by dsimp [i]; omega
      have eq : R t=C i := by rw [←date]; exact runAdd i
      rw [eq]
      have aEq : (C i).tapeA=mid.tapeA := (cornerFields i iFit).1
      rw [aEq]
      exact exterior len (Nat.le_refl _) z outside

end TwoTapes.Physical.Preparation
