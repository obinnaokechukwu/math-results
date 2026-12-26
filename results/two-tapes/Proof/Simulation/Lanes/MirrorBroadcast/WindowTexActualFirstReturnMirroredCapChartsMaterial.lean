module
public import WindowTexActualFirstReturnMirroredShortCapMeasuredMaterial
public import WindowTexRefinedActualFullBpPut
public import WindowTexActualFirstReturnBRecordReadsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Transport the actual returned child and retained parent charts
over the real mirrored cap. The cap's sole altered outer B symbol
is outside the header, child, and stationary record; the Bp reader
at the possibly stamped address factors through the genuine raw B.
No fresh short-A premise is supplied. -/
theorem texActualFirstReturnMirroredCapChartsMaterial {a b p h k : Nat}
    (hg : 0<h) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (token first last : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b))→Bool)
    (mark : Fin (TexOriginalSharedFrameB p (TexFixedArithRaw b))→Fin k→Bool)
    (recordEnd : Fin (TexOriginalSharedFrameB p (TexFixedArithRaw b))→Bool)
    (c y : Configuration 3 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (Bp : Int) (s e n stationN center : Nat)
    (homeA : y.headA=c.headA) (homeB : y.headB=c.headB)
    (headerBefore : Bp+Int.ofNat s≤c.headB-2) :
    let gr:=texEpochRecordGuidePos hg
    let bp:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=1)
    let low:=fun w : Fin (2*TexSelectedAllocatorFullA p a)=>rulerLowBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hp
      (stationarySlotOld (by decide : 0<2) w)))
    (∀ z, texActualFirstReturnShortCapProtectedMaterial hp hw ha hA (y.tapeA z)=texActualFirstReturnShortCapProtectedMaterial hp hw ha hA (c.tapeA z)) →
    (∀ z,stationarySlotOld gr (y.tapeB z)=stationarySlotOld gr (c.tapeB z)) →
    (∀ z,z≠c.headB-2 → y.tapeB z=c.tapeB z) →
    (∀ i<e,token (c.tapeB (c.headB+Int.ofNat i))=true ∧ first (c.tapeB (c.headB+Int.ofNat i))=decide (i=0) ∧
      last (c.tapeB (c.headB+Int.ofNat i))=decide (i+1=e)) →
    (e=0→token (c.tapeB c.headB)=false) →
    (∀ i<n,texActualFirstReturnBEndMaterial hd hh hr gr (c.tapeB (c.headB+Int.ofNat e+Int.ofNat i))=(if i+1=n then 1 else 0)) →
    (∀ i<n,low (c.tapeA (c.headA+Int.ofNat i))=decide (i=0)) →
    (∀ z,Bp≤z→z≤c.headB-2→bp (c.tapeB z)=decide (z=Bp)) →
    (∀ i<s,token (c.tapeB (Bp+Int.ofNat i))=true ∧ last (c.tapeB (Bp+Int.ofNat i))=decide (i+1=s)) →
    (∀ i<stationN,recordEnd (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat s+Int.ofNat i)))=decide (i+1=stationN)) →
    (∀ i<stationN,∀ j,mark (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat s+Int.ofNat i))) j=decide (i=center)) →
    (∀ i<e,token (y.tapeB (y.headB+Int.ofNat i))=true ∧ first (y.tapeB (y.headB+Int.ofNat i))=decide (i=0) ∧
      last (y.tapeB (y.headB+Int.ofNat i))=decide (i+1=e)) ∧
    (e=0→token (y.tapeB y.headB)=false) ∧
    (∀ i<n,texActualFirstReturnBEndMaterial hd hh hr gr (y.tapeB (y.headB+Int.ofNat e+Int.ofNat i))=(if i+1=n then 1 else 0)) ∧
    (∀ i<n,low (y.tapeA (y.headA+Int.ofNat i))=decide (i=0)) ∧
    (∀ z,Bp≤z→z≤y.headB-2→bp (y.tapeB z)=decide (z=Bp)) ∧
    (∀ i<s,token (y.tapeB (Bp+Int.ofNat i))=true ∧ last (y.tapeB (Bp+Int.ofNat i))=decide (i+1=s)) ∧
    (∀ i<stationN,recordEnd (stationarySlotOld gr (y.tapeB (Bp+Int.ofNat s+Int.ofNat i)))=decide (i+1=stationN)) ∧
    (∀ i<stationN,∀ j,mark (stationarySlotOld gr (y.tapeB (Bp+Int.ofNat s+Int.ofNat i))) j=decide (i=center)) := by
  intro gr bp low keep raw exterior child zero record nav guide header endChart markChart
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have away : c.headB+Int.ofNat i≠c.headB-2 := by
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [homeB,exterior _ away]
    exact child i hi
  · intro ez
    rw [homeB,exterior _ (by omega)]
    exact zero ez
  · intro i hi
    have away : c.headB+Int.ofNat e+Int.ofNat i≠c.headB-2 := by
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [homeB,exterior _ away]
    exact record i hi
  · intro i hi
    rw [homeA]
    have same:=(texActualFirstReturnShortCapProtectedFieldsMaterial hp hN hw ha hA _ _ (keep (c.headA+Int.ofNat i))).2.2.2
    have lowHeld : low (y.tapeA (c.headA+Int.ofNat i))=low (c.tapeA (c.headA+Int.ofNat i)) :=
      congrArg (fun w=>rulerLowBit (unitRulerBits w)) same
    rw [lowHeld]
    exact nav i hi
  · intro z lo hi
    rw [homeB] at hi
    have eq : bp (y.tapeB z)=bp (c.tapeB z) := by
      unfold bp texRefinedActualFullBpRead
      rw [raw z]
    rw [eq]
    exact guide z lo hi
  · intro i hi
    have away : Bp+Int.ofNat i≠c.headB-2 := by
      simp only [Int.ofNat_eq_natCast] at headerBefore ⊢
      omega
    rw [exterior _ away]
    exact header i hi
  · intro i hi
    rw [raw]
    exact endChart i hi
  · intro i hi j
    rw [raw]
    exact markChart i hi j

end TwoTapes.Physical.Preparation
