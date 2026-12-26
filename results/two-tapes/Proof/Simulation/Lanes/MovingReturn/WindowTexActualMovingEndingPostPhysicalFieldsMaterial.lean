module
public import WindowTexActualMirrorRawShortShelfHeaderFactorMaterial
public import WindowTexCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw
public import WindowTexActualMovingStageObserversMaterial
public import WindowTexActualLateStationCausalInvariantMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Every original physical reader needed by the failed scan and
subsequent late station follows from the very same measured
ending's navigation and raw mirror custody. Raw parent header,
corrected shelf and short ruler are independent from lane data. -/
theorem texActualMovingEndingPostPhysicalFieldsMaterial {q qa a b p h:Nat}
    (ha0:0<a)(hN:0<ConsumedPackedB a)(hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))(hA:0<TexActualDetectorDeepRawA a)
    (h0:0<2*b)(hc:0<TexFixedArithBase b)(hb:0<ConsumedPackedB (TexFixedArithBase b))(hp:0<p)(hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))(hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg:0<h)
    (A1 maxA Bp W Bc B0 ALo:Int)(s e m u j:Nat)
    (bpW:Bp<W)(wRoom:W≤Bc-1)
    (allocated:Configuration qa (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (flag finish:Configuration q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)):
    let gr:=texEpochRecordGuidePos hg
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    let low:=fun w=>rulerLowBit (unitRulerBits (nav w))
    let home:=fun w=>texSelectedAllocatorRawOrigin ha0 (nav w)
    let guide:=texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr
    let second:=fun w=>texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)
    let shelf:=fun w=>texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld gr w)
    let header:=fun w=>(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr w))
    (∀ z,nav (finish.tapeA z)=nav (flag.tapeA z)) →
    (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (finish.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (flag.tapeB z))) →
    (∀ z,low (flag.tapeA z)=low (allocated.tapeA z)) →
    (∀ z,A1≤z → z≤maxA → home (flag.tapeA z)=decide (z=A1)) →
    (∀ i<m,let w:=second (flag.tapeB (B0+Int.ofNat i));rulerLowBit (unitRulerBits w)=decide (i=0)∧rulerHighBit (unitRulerBits w)=decide (i+1=m)) →
    (∀ v,W≤v → v≤Bc-1 → decide (guide (flag.tapeB v)=1)=decide (v=Bc-1)) →
    (∀ v,Bp≤v → v≤Bc-2 → decide (guide (flag.tapeB v)=1)=decide (v=Bp)) →
    (∀ i<s,header (flag.tapeB (Bp+Int.ofNat i))=decide (i+1=s)) →
    (∀ i<e,let w:=shelf (flag.tapeB (Bp+Int.ofNat i));unaryShortShelfActive hb w=true∧unaryShortShelfFirst w=decide (i=0)∧unaryShortShelfLast w=decide (i+1=e)) →
    (∀ i<u,let w:=flag.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) →
    texSlotCounterValue u (fun i=>F.digit (flag.tapeB (ALo+Int.ofNat i)))=j →
    (∀ z,low (finish.tapeA z)=low (allocated.tapeA z)) ∧
    (∀ z,A1≤z → z≤maxA → home (finish.tapeA z)=decide (z=A1)) ∧
    (∀ i<m,let w:=second (finish.tapeB (B0+Int.ofNat i));rulerLowBit (unitRulerBits w)=decide (i=0)∧rulerHighBit (unitRulerBits w)=decide (i+1=m)) ∧
    (∀ v,Bp≤v → v≤Bc-1 → guide (finish.tapeB v)=if v=Bp∨v=Bc-1 then 1 else 0) ∧
    (∀ i<s,header (finish.tapeB (Bp+Int.ofNat i))=decide (i+1=s)) ∧
    (∀ i<e,let w:=shelf (finish.tapeB (Bp+Int.ofNat i));unaryShortShelfActive hb w=true∧unaryShortShelfFirst w=decide (i=0)∧unaryShortShelfLast w=decide (i+1=e)) ∧
    (∀ i<u,let w:=finish.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) ∧
    texSlotCounterValue u (fun i=>F.digit (finish.tapeB (ALo+Int.ofNat i)))=j := by
  intro gr F nav low home guide second shelf header navHeld mirror oldLow oldHome oldShort right left oldHeader oldShelf oldRuler oldIndex
  have raw(z:Int):=texActualMirrorRawShortShelfHeaderFactorMaterial hg hb hp hB hd hh hr (finish.tapeB z) (flag.tapeB z) (mirror z)
  have arith(z:Int):=texCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw hg h0 hc hb hp hB hd hh hr (finish.tapeB z) (flag.tapeB z) (mirror z)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z
    exact (congrArg (fun w=>rulerLowBit (unitRulerBits w)) (navHeld z)).trans (oldLow z)
  · intro z lo hi
    exact (congrArg (texSelectedAllocatorRawOrigin ha0) (navHeld z)).trans (oldHome z lo hi)
  · intro i hi
    have eq:second (finish.tapeB (B0+Int.ofNat i))=second (flag.tapeB (B0+Int.ofNat i)):=(raw _).1
    rw [eq]
    exact oldShort i hi
  · intro v lo hi
    have actual:guide (finish.tapeB v)=guide (flag.tapeB v):=(arith v).2.2.2
    rw [actual]
    have bit:decide (guide (flag.tapeB v)=1)=decide (v=Bp∨v=Bc-1):=by
      by_cases h:W≤v
      · rw [right v h hi]
        have ne:v≠Bp:=by omega
        simp only [ne,false_or]
      · have less:v≤Bc-2:=by omega
        rw [left v lo less]
        have ne:v≠Bc-1:=by omega
        simp only [ne,or_false]
    by_cases endpoint:v=Bp∨v=Bc-1
    · rw [ite_eq_left endpoint]
      apply of_decide_eq_true
      exact bit.trans (decide_eq_true endpoint)
    · rw [ite_eq_right endpoint]
      have h:guide (flag.tapeB v)≠1:=of_decide_eq_false (bit.trans (decide_eq_false endpoint))
      have bound: (guide (flag.tapeB v)).val<2:=(guide (flag.tapeB v)).isLt
      have n:(guide (flag.tapeB v)).val≠1:=fun eq=>h (Fin.ext eq)
      apply Fin.ext
      change (guide (flag.tapeB v)).val=0
      omega
  · intro i hi
    exact (raw _).2.2.trans (oldHeader i hi)
  · intro i hi
    have eq:shelf (finish.tapeB (Bp+Int.ofNat i))=shelf (flag.tapeB (Bp+Int.ofNat i)):=(raw _).2.1
    rw [eq]
    exact oldShelf i hi
  · intro i hi
    exact ⟨(arith _).2.1.trans (oldRuler i hi).1,(arith _).2.2.1.trans (oldRuler i hi).2⟩
  · exact (texSlotCounterValueCongr u (fun i=>F.digit (finish.tapeB (ALo+Int.ofNat i)))
      (fun i=>F.digit (flag.tapeB (ALo+Int.ofNat i))) (fun i _=>(arith _).1)).trans oldIndex

end TwoTapes.Physical.Preparation
