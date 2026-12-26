module
public import WindowTexActualFirstStartupSentinelModesNeverReturnedMaterial
public import WindowTexActualSelectedAllocatedFirstReverseLowMaterial
public import WindowTexActualSentinelFirstAllocatedLowMarkerMaterial
public import WindowTexActualR6StartupSentinelMeasuredHomeMaterial
public import WindowTexActualSelectedFixedR6StrictChildCallerMaterial
public import WindowTexActualFixedOldQuietPhysicalPrefixMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The actual selected allocator producer now realizes the
rightmost allocated slot-low marker and reverse A-home on the
same fixed actual R6/epoch/sentinel P. The actual native tiled
NavA low chart (326, before home) determines the first low at
reverse width-1. Actual sentinel projection and mounted home
give the measured physical scan; the literal marker proof then
pins every visited outer A endpoint digit, with no extra pass.
The actual inner A and full B are held, and every paid prefix
is actual quiet Work on the same selected P. -/
theorem texActualSelectedFixedR6SentinelMarkedHomePaidMaterialAndNonreturn
    {q a rA p b h k g opening closing : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hrA : 0<rA)
    (_hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hB : 0<TexFixedArithRaw b) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))(hg : 0<h)
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (enc : Fin p≃(Fin k→Fin g×Bool))
    (old : Table q (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (full : Table W.startupModes (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (allocatorStop : Fin W.startupModes)
    (H : Table 3 (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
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
    (ordinal coin cursor slots width : Nat) (slotsPos:0<slots) (widthPos:0<width)
    (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (A1 : Int)
    (c : Configuration ((q+texActualR6CoreExtraMaterial W)+texActualEpochGlobalExtraMaterial opening closing+1)
      (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (ownsA ownsB : Int→Prop) (park : ownsB c.headB)
    (atA : c.headA=A1+Int.ofNat (slots*width-1))
    (lease : ∀ i<slots*width,ownsA (A1+Int.ofNat i)) :
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    let D:=TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    let home:=texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hrA
    let low:=texActualSelectedStartupSlotLowMaterial hN hw ha hA hrA
    let high:=fun w : Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hrA (stationarySlotOld (by decide : 0<2) w)))
    let oldA:=texActualParkedASeekMaterial (b:=D) (fun w : Fin A=>home (stationarySlotOld (by decide : 0<2) w)) .reverse
    let gr:=texEpochRecordGuidePos hg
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
    let zero:=lift (texActualR6ZeroModeMaterial q W)
    let returned:=lift (texActualR6ReturnedModeMaterial q W)
    let code:=@texActualLaneGuideCallerCode (TexEpochRecordGuideSize h)
      (TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) gr
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let _live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let coreEpoch:=texActualEpochGlobalCallerTableMaterial core code token T
      (texActualR6PeekModeMaterial q W) rootEntry (texActualR6ZeroModeMaterial q W)
    let S:=texActualR6StartupSentinelTableMaterial opening closing W allocatorStop coreEpoch home low
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let len:=slots*width
    let R:=run S c
    let wrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x (0:Fin 1) ordinal coin cursor latch
    c.state=Fin.castSucc prod →
    (∀ i<len,home (stationarySlotOld (by decide : 0<2) (c.tapeA (A1+Int.ofNat i)))=decide (i=0)) →
    (∀ j<slots,∀ t<width,low (stationarySlotOld (by decide : 0<2) (c.tapeA (A1+Int.ofNat (j*width+t))))=decide (t=0)) →
    (R len).state=Fin.castSucc done ∧ (R len).headA=A1 ∧ (R len).headB=c.headB ∧
    (∀ t≤len,(∀ z,stationarySlotOld (by decide : 0<2) ((R t).tapeA z)=stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
      (R t).tapeB=c.tapeB ∧ ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ n≤len,∀ i<n,stationarySlotPayload (by decide : 0<2) ((R n).tapeA (c.headA-Int.ofNat i))=
      if i=width-1 then (1:Fin 2) else 0) ∧
    (∀ n≤len,∀ z,(∀ i<n,z≠c.headA-Int.ofNat i)→(R n).tapeA z=c.tapeA z) ∧
    (∀ t≤len,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap c)=
      some (wrap (R t),texTwoTapeOriginalQuietReports R cursor ordinal 0 t)) ∧
    (∀ t≤len,(R t).state≠returned) := by
  intro E A D Q home low high oldA gr raw base U V read token put unit launch core lift zero returned code
    prod live done coreEpoch S P len R wrap atProducer homeChart tiles
  have positive:0<len := Nat.mul_pos slotsPos widthPos
  have scalar:=texActualSelectedAllocatedFirstReverseLowMaterial hN hw ha hA hrA c A1 slots width slotsPos widthPos atA tiles
  obtain ⟨firstFits,lowBefore,lowAt⟩:=scalar
  have actual:=texActualR6StartupSentinelMeasuredHomeMaterial opening closing W allocatorStop coreEpoch home low
    c len positive A1 atProducer atA homeChart ownsA ownsB park lease
  obtain ⟨mounted,_past,_hit,finalState,finalA,finalB,fields⟩:=actual
  let seed4 : Configuration 4 A D:=⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩
  let seed3:=texActualSentinelEntryProject seed4
  let R3:=run (texRefinedSentinelAHomeTable home low) seed3
  have addr (i : Nat) (hi:i<len) :
      c.headA-Int.ofNat i=A1+Int.ofNat (len-1-i) := by
    rw [atA]
    simp only [Int.ofNat_eq_natCast]
    omega
  have reverseChart : ∀ i<len,home (stationarySlotOld (by decide : 0<2) (seed3.tapeA (seed3.headA-Int.ofNat i)))=decide (i+1=len) := by
    intro i hi
    change home (stationarySlotOld (by decide : 0<2) (c.tapeA (c.headA-Int.ofNat i)))=_
    rw [addr i hi,homeChart _ (by omega)]
    exact decide_eq_decide.mpr (by omega)
  have marked:=texActualSentinelMeasuredFirstLowMarkerMaterial home low seed3 rfl len (width-1) positive firstFits
    reverseChart lowBefore lowAt
  have sameA (t : Nat) (ht:t≤len) : (R t).tapeA=(R3 t).tapeA := by
    have p:=congrArg Configuration.tapeA (mounted t ht)
    have e:=texActualSentinelEntryRunProjects home low seed4 t
    exact p.trans (congrArg Configuration.tapeA e)
  have awayLoc (i : Fin (texActualR6CoreRangeWidthMaterial W 0)) :
      Fin.castSucc (phaseSpliceOldMode E (texActualR6CoreModeMaterial q W 0 i))≠zero := by
    intro eq
    have h:=texActualEpochSentinelOldModeInjectiveMaterial opening closing eq
    exact (texActualR6CorePhysicalBankOutsideDispatchMaterial q W 0 (by decide) i).2.2.2.2 h
  have modeAway (i : Fin 4) : texActualProducerSentinelMode prod live done i≠zero := by
    by_cases p:i=0
    · subst i
      exact awayLoc (texActualR6StartupSentinelProducerLocalMaterial W allocatorStop)
    · by_cases l:i=1
      · subst i
        exact awayLoc (texActualR6StartupSentinelHomeLocalMaterial W 0)
      · by_cases new:i=2
        · subst i
          exact texActualProducerSentinelLastApart _
        · have d:i=3 := by
            apply Fin.ext
            have a0:i.val≠0:=fun e=>p (Fin.ext e)
            have a1:i.val≠1:=fun e=>l (Fin.ext e)
            have a2:i.val≠2:=fun e=>new (Fin.ext e)
            have hi:=i.isLt
            omega
          subst i
          exact awayLoc (texActualR6StartupSentinelHomeLocalMaterial W 1)
  have safe : ∀ t<len,(R t).state≠zero := by
    intro t ht
    have eq : R t=texActualProducerSentinelMountCfg prod live done (run (texActualSentinelEntryTable home low) seed4 t) :=
      mounted t (Nat.le_of_lt ht)
    rw [eq]
    exact modeAway _
  have work:=texActualFixedOldQuietPhysicalPrefixMaterial S zero returned launch high unit (0:Fin 1) c source coins
    ordinal coin cursor len latch safe
  have nonreturn : ∀t≤len,(R t).state≠returned:=by
    intro t ht
    have eq : R t=texActualProducerSentinelMountCfg prod live done (run (texActualSentinelEntryTable home low) seed4 t):=mounted t ht
    rw [eq]
    exact (texActualFirstStartupSentinelModesNeverReturnedMaterial q opening closing W allocatorStop).2.2 _
  refine ⟨finalState,finalA,finalB,fields,?_,?_,work,nonreturn⟩
  · intro n hn i hi
    rw [sameA n hn]
    exact marked.1 n hn i hi
  · intro n hn z exterior
    rw [sameA n hn]
    exact marked.2 n hn z exterior

end TwoTapes.Physical.Preparation
