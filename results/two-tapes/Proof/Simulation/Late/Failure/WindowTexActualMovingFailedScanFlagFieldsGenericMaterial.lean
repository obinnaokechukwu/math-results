module
public import WindowTexActualMovingEndingFlagHistoryChartMaterial
public import WindowTexActualMovingEndingFlagShortHeaderShelfMaterial
public import WindowTexActualMovingEndingHistoryFromMeasuredExteriorMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The ending current flag carries the same actual parent live
history. The measured child has left only its real current A slot,
and the actual returned reauthor/fit/flag preserves prior raw A
outside it and B below W. Current tile navigation and flag are
the genuine authored fields. All earlier retired and stationary
facts for the writeback are derived rather than supplied. -/
theorem texActualMovingFailedScanFlagFieldsGenericMaterial {q a b p h k g:Nat}
    (ha0:0<a) (hp:0<p) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (h0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b)))) (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg:0<h)
    (D:(Fin (k+1) → Bool)≃Fin h) (E:Fin p≃(Fin k → Fin g×Bool)) (filler:Fin g)
    (mode:Fin q) (A1 Bp D0 W Bc B0 ALo:Int) (K L m u e n:Nat)
    (mp:0<m) (Kroom:8≤K) (width:2^u*m=L) (layout:W=D0+Int.ofNat (4*L)+1)
    (s:Nat)(maxA:Int)(maxTop:maxA<A1+Int.ofNat (K*L))
    (shortRoom:∀ i<m,B0+Int.ofNat i<Bc)(headerRoom:Bp+Int.ofNat s≤W)(scale:e≤s)
    (parent logical out:TexActualVirtualRecordMaterial k g) (origin:Fin k → Int)
    (reverse:Fin k → Bool) (used:Fin k → Nat) (trail:Fin k → Int)
    (referenceA:Int → Fin (2*TexSelectedAllocatorFullA p a))
    (referenceB:Int → Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (x resumed reached flag:Configuration q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (history:TexActualMovingLiveHistoryFullReferenceMaterial ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg D E filler mode
      A1 Bp D0 W Bc B0 ALo K L m u e n parent logical origin reverse used trail referenceA referenceB x)
    (returnMode:Fin q)(returnPaid:Nat)
    (stage:TexActualMovingReturnedPhysicalStageMaterial ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg D E filler returnMode true
      (A1+Int.ofNat ((1+n)*(K*m))) W Bc B0 ALo m u e (1+n) K returnPaid
      (texActualMovingCenterAtMaterial origin reverse used n) reverse used out x resumed reached)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (cursor:Nat) (rows:List (Fin k → Fin g))
    (actual:texActualVirtualRun source m cursor logical=some (out,rows)):
    let Aj:=A1+Int.ofNat ((1+n)*(K*m))
    let Aobs:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    let low:=fun w=>rulerLowBit (unitRulerBits (Aobs w))
    let home:=texActualRetainedOriginReadMaterial ha0 hN hw ha hA hp
    (∀ z,z<Aj∨Aj+Int.ofNat (K*m)≤z → flag.tapeA z=x.tapeA z) →
    (∀ z,z<W → flag.tapeB z=x.tapeB z) →
    (∀ i<K*m,low (flag.tapeA (Aj+Int.ofNat i))=decide (i=0)∧home (flag.tapeA (Aj+Int.ofNat i))=false) →
    texEpochSlotOneWindowCap (flag.tapeA Aj)=true →
    let gr:=texEpochRecordGuidePos hg
    (∀ z,stationarySlotOld gr (flag.tapeB z)=stationarySlotOld gr (reached.tapeB z)) →
    (∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (referenceB (Bp+Int.ofNat i))))=decide (i+1=s)) →
    (∀ i<e,let w:=texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld gr (referenceB (Bp+Int.ofNat i)));
      unaryShortShelfActive hb w=true∧unaryShortShelfFirst w=decide (i=0)∧unaryShortShelfLast w=decide (i+1=e)) →
    (∀ z,low (flag.tapeA z)=low (referenceA z)) ∧
    (∀ i≤6*m,texEpochSlotOneWindowCap (flag.tapeA (A1+Int.ofNat i))=decide (i=6*m)) ∧
    (∀ i≤n,texEpochSlotOneWindowCap (flag.tapeA (A1+Int.ofNat ((1+i)*(K*m))))=decide (i=n)) ∧
    (∀ z,A1≤z → z≤maxA → home (flag.tapeA z)=decide (z=A1)) ∧
    (∀ i<m,let w:=texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr (flag.tapeB (B0+Int.ofNat i)));
      rulerLowBit (unitRulerBits w)=decide (i=0)∧rulerHighBit (unitRulerBits w)=decide (i+1=m)) ∧
    (∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (flag.tapeB (Bp+Int.ofNat i))))=decide (i+1=s)) ∧
    (∀ i<e,let w:=texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld gr (flag.tapeB (Bp+Int.ofNat i)));
      unaryShortShelfActive hb w=true∧unaryShortShelfFirst w=decide (i=0)∧unaryShortShelfLast w=decide (i+1=e)) := by
  intro Aj Aobs low home exterior below tile capNow gr rawB headerRef shelfRef
  obtain ⟨lowAll,_chart,_firstShort,cap,flags,_retiredShort,homeAll,_retired,_outside,belowRef,_stationLeft,_stationHigh,_trail,_headRange⟩:=
    texActualMovingEndingFlagHistoryChartMaterial ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg D E filler mode
      A1 Bp D0 W Bc B0 ALo K L m u e n mp Kroom width layout parent logical out origin reverse used trail referenceA referenceB x flag history
      source cursor rows actual exterior below tile capNow
  obtain ⟨flagShort,flagHeader,flagShelf⟩:=
    texActualMovingEndingFlagShortHeaderShelfMaterial ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg D E filler returnMode true
      Aj Bp W Bc B0 ALo s m u e (1+n) K returnPaid (texActualMovingCenterAtMaterial origin reverse used n) reverse used out
      x resumed reached flag stage referenceB shortRoom headerRoom scale rawB belowRef headerRef shelfRef
  exact ⟨lowAll,cap,flags,(fun z lo hi=>homeAll z lo (hi.trans_lt maxTop)),flagShort,flagHeader,flagShelf⟩

end TwoTapes.Physical.Preparation
