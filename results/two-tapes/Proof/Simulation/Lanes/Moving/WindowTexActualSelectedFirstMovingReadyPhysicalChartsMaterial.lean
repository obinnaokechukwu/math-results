module
public import WindowTexActualInitialMovingReadyMaterial
public import WindowTexCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw
public import WindowTexActualInitialLaneInvariantMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual first moving inlet charts from the attained all-lane
local endpoint and true cue reference. The final10 echoes both physical
tapes; no moving bank is assumed. Distinct raw Bp factor, selected
guide zero, W-high, directed B ruler, and preserved Nav low. -/
theorem texActualSelectedFirstMovingReadyPhysicalChartsMaterial {p a b h k : Nat}
    (hp : 0<p) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (D : (Fin (k+1)→Bool)≃Fin h) (hg : 0<h)
    (A1 W Bc B0 : Int) (m K slots : Nat) (mp : 0<m) (Kroom : 8≤K) (slotRoom : 2≤slots)
    (beforeA attainedA readyA : Int→Fin (TexActualSuccessShiftA p a))
    (beforeB attainedB readyB : Int→Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (aEcho : readyA=attainedA) (bEcho : readyB=attainedB)
    (navHeld : ∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (attainedA z)=
      texActualMovingStageNavReadMaterial hN hw ha hA hp (beforeA z))
    (cueLow : ∀ j<slots,∀ t<K*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (beforeA (A1+Int.ofNat (j*(K*m)+t)))))=decide (t=0))
    (bShort : ∀ i<m,let w:=texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (attainedB (B0+Int.ofNat (m-1-i)))
      rulerHighBit w=decide (i=0) ∧ rulerLowBit w=decide (i+1=m))
    (wHigh : ∀ i≤6*m,texEpochLaneGuideRead D hg (attainedB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (zero : ∀ l : Fin k,∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-2 → texEpochLaneGuideRead D hg (attainedB z) l.castSucc=false)
    (rawHeld : ∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (attainedB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (beforeB z)))
    (cueRight : ∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-1 →
      decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (beforeB z)=(1:Fin 2))=decide (z=Bc-1)) :
    (∀ i<m,let w:=texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (readyB (B0+Int.ofNat i))
      rulerLowBit w=decide (i=0) ∧ rulerHighBit w=decide (i+1=m)) ∧
    (∀ i≤4*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (readyA (A1+Int.ofNat (K*m)+Int.ofNat i))))=decide (i=0)) ∧
    (∀ z,W+Int.ofNat m≤z → z≤W+Int.ofNat (6*m) → texEpochLaneGuideRead D hg (readyB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m))) ∧
    (∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-1 →
      decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (readyB z)=(1:Fin 2))=decide (z=Bc-1)) ∧
    (∀ l : Fin k,∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-2 → texEpochLaneGuideRead D hg (readyB z) l.castSucc=false) :=by
  subst readyA
  subst readyB
  refine ⟨?_,?_,?_,?_,zero⟩
  · intro i hi
    let j:=m-1-i
    have hj : j<m:=by dsimp [j]; omega
    have index : m-1-j=i:=by dsimp [j]; omega
    have h:=bShort j hj
    rw [index] at h
    have lo : j+1=m ↔ i=0:=by dsimp [j]; omega
    have high : j=0 ↔ i+1=m:=by dsimp [j]; omega
    exact ⟨h.2.trans (decide_eq_decide.mpr lo),h.1.trans (decide_eq_decide.mpr high)⟩
  · intro i hi
    have room : 4*m<K*m:=Nat.mul_lt_mul_of_pos_right ((by decide : 4<8).trans_le Kroom) mp
    have lt : i<K*m:=hi.trans_lt room
    rw [navHeld]
    have field:=cueLow 1 (lt_of_lt_of_le (by decide : 1<2) slotRoom) i lt
    rw [Nat.one_mul,show Int.ofNat (K*m+i)=Int.ofNat (K*m)+Int.ofNat i from (Int.ofNat_add_ofNat _ _).symm,←Int.add_assoc] at field
    exact field
  · intro z lo hi
    have wx : W≤z:=le_trans (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le m))) lo
    let i:=(z-W).toNat
    have cast : Int.ofNat i=z-W:=Int.toNat_of_nonneg (sub_nonneg.mpr wx)
    have address : W+Int.ofNat i=z:=by rw [cast]; omega
    have bound : i≤6*m:=by
      apply Int.ofNat_le.mp
      change Int.ofNat i≤Int.ofNat (6*m)
      rw [cast]
      omega
    have atHigh : i=6*m ↔ z=W+Int.ofNat (6*m):=by
      constructor
      · intro eq
        rw [←address,eq]
      · intro eq
        apply Int.ofNat_inj.mp
        change Int.ofNat i=Int.ofNat (6*m)
        rw [cast,eq]
        omega
    rw [←address]
    exact (wHigh i bound).trans (decide_eq_decide.mpr (by rw [address]; exact atHigh))
  · intro z lo hi
    have observer:=(texCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw hg h0 hc hb hp hB hd hh hr
      (attainedB z) (beforeB z) (rawHeld z)).2.2.2
    rw [observer]
    exact cueRight z lo hi

end TwoTapes.Physical.Preparation
