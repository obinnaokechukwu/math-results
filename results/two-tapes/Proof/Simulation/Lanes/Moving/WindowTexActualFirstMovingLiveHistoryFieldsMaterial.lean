module
public import WindowTexActualMovingLiveHistoryFullReferenceMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

structure TexActualFirstMovingLiveAFieldsMaterial {q a b p h k g:Nat}
    (ha0:0<a) (hp:0<p) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (h0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b)))) (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg:0<h)
    (D:(Fin (k+1)→Bool)≃Fin h) (E:Fin p≃(Fin k→Fin g×Bool)) (filler:Fin g)
    (mode:Fin q) (A1 _Bp _D0 W Bc B0 ALo:Int) (K L m u e:Nat)
    (_parent logical:TexActualVirtualRecordMaterial k g) (origin:Fin k→Int)
    (reverse:Fin k→Bool) (used:Fin k→Nat) (_trail:Fin k→Int)
    (referenceA:Int→Fin (2*TexSelectedAllocatorFullA p a))
    (x:Configuration q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) : Prop where
  inlet:∃ head:Fin k→Nat,TexActualMovingPhysicalInputMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg D E mode (decide (1+1<2^u))
    (A1+Int.ofNat (K*m)) W Bc B0 ALo m u e 1 logical head used origin reverse x
  future:TexActualMovingFutureIncomingMaterial hp E A1 K m (2^u) 1 origin reverse used filler logical x.tapeA
  referenceLow:∀i<2^u,∀t<K*m,rulerLowBit (unitRulerBits
    (texActualMovingStageNavReadMaterial hN hw ha hA hp (referenceA (A1+Int.ofNat (i*(K*m)+t)))))=decide (t=0)
  navAll:∀z,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (x.tapeA z)))=
    rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (referenceA z)))
  firstShort:∀i<m,let w:=texActualDetectorFixedShortRead hp ha hA (x.tapeA (A1+Int.ofNat i))
    rulerLowBit w=decide (i=0)∧rulerHighBit w=decide (i+1=m)
  firstCap:∀i≤6*m,texEpochSlotOneWindowCap (x.tapeA (A1+Int.ofNat i))=decide (i=6*m)
  home:∀z,A1≤z→z<A1+Int.ofNat (K*L)→texActualRetainedOriginReadMaterial ha0 hN hw ha hA hp (x.tapeA z)=decide (z=A1)
  nextShort:∀i,i+1<2^u→1<i→∀t<m,let w:=texActualDetectorFixedShortRead hp ha hA (x.tapeA (A1+Int.ofNat (i*(K*m)+t)))
    rulerLowBit w=decide (t=0)∧rulerHighBit w=decide (t+1=m)

structure TexActualFirstMovingLiveBFieldsMaterial {q a b p h k g:Nat}
    (_ha0:0<a) (hp:0<p) (_hN:0<ConsumedPackedB a) (_hw:0<UnitRulerB (ConsumedPackedB a))
    (_ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (_hA:0<TexActualDetectorDeepRawA a)
    (h0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b)))) (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg:0<h)
    (D:(Fin (k+1)→Bool)≃Fin h) (E:Fin p≃(Fin k→Fin g×Bool)) (_filler:Fin g)
    (_mode:Fin q) (_A1 Bp D0 W Bc _B0 _ALo:Int) (_K L m _u _e:Nat)
    (parent logical:TexActualVirtualRecordMaterial k g) (origin:Fin k→Int)
    (reverse:Fin k→Bool) (used:Fin k→Nat) (trail:Fin k→Int)
    (_referenceA:Int→Fin (2*TexSelectedAllocatorFullA p a))
    (x:Configuration q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) : Prop where
  outsideStation:TexActualMovingStationaryOutsideCoveredMaterial
    (fun w l=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) l)
    D0 L m 0 parent origin reverse used logical x.tapeB
  stationLeft:∀z,D0≤z→z≤D0+Int.ofNat (4*L)→texEpochRecordLeftRead hg (x.tapeB z)=decide (z=D0)
  stationHigh:∀z,D0≤z→z≤D0+Int.ofNat (4*L)→texEpochLaneGuideRead D hg (x.tapeB z) (Fin.last k)=decide (z=D0+Int.ofNat (4*L))
  trailChart:∀l:Fin k,∀z,D0≤z→z≤D0+Int.ofNat (4*L)→texEpochLaneGuideRead D hg (x.tapeB z) l.castSucc=decide (z=trail l)
  trailCoord:∀l,parent.head l+(trail l-D0)-Int.ofNat (2*L)=texActualSignedWindowColumnMaterial origin reverse m 0 l
  wholeLeft:∀z,W≤z→z≤Bc-2→texEpochRecordLeftRead hg (x.tapeB z)=decide (z=W)
  rawHome:∀z,Bp≤z→z≤Bc-2→
    decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (x.tapeB z)=(1:Fin 2))=decide (z=Bp)
  inclusiveZero:∀l:Fin k,∀z,W+Int.ofNat (6*m)≤z→z≤Bc-2→texEpochLaneGuideRead D hg (x.tapeB z) l.castSucc=false

theorem texActualFirstMovingLiveHistoryOfFieldsMaterial {q a b p h k g:Nat}
    (ha0:0<a) (hp:0<p) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (h0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b)))) (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg:0<h)
    (D:(Fin (k+1)→Bool)≃Fin h) (E:Fin p≃(Fin k→Fin g×Bool)) (filler:Fin g)
    (mode:Fin q) (A1 Bp D0 W Bc B0 ALo:Int) (K L m u e:Nat)
    (parent logical:TexActualVirtualRecordMaterial k g) (origin:Fin k→Int)
    (reverse:Fin k→Bool) (used:Fin k→Nat) (trail:Fin k→Int)
    (referenceA:Int→Fin (2*TexSelectedAllocatorFullA p a))
    (x:Configuration q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (live:1<2^u)
    (aa:TexActualFirstMovingLiveAFieldsMaterial ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg D E filler mode A1 Bp D0 W Bc B0 ALo K L m u e parent logical origin reverse used trail referenceA x)
    (bb:TexActualFirstMovingLiveBFieldsMaterial ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg D E filler mode A1 Bp D0 W Bc B0 ALo K L m u e parent logical origin reverse used trail referenceA x) :
    TexActualMovingLiveHistoryFullReferenceMaterial ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg D E filler mode
      A1 Bp D0 W Bc B0 ALo K L m u e 0 parent logical origin reverse used trail referenceA x.tapeB x :=by
  have centerZero:=texActualMovingCenterAtZeroMaterial origin reverse used
  refine ⟨by omega,?_,?_,?_,bb.outsideStation,aa.referenceLow,aa.navAll,aa.firstShort,aa.firstCap,aa.home,?_,?_,aa.nextShort,
    fun _ _=>rfl,bb.stationLeft,bb.stationHigh,bb.trailChart,bb.trailCoord,bb.wholeLeft,bb.rawHome,bb.inclusiveZero⟩
  · rw [centerZero]
    simpa only [Nat.add_zero,Nat.one_mul] using aa.inlet
  · intro i hi
    omega
  · rw [centerZero]
    exact aa.future
  · intro i hi
    omega
  · intro i hi
    omega

end TwoTapes.Physical.Preparation
