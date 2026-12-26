module
public import WindowTexActualEnlargedFirstBroadcastSentinelChartMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Whole actual attained cue Nav-low and outer edge chart. The reset
owns only the first tile; its measured low/edge paint and the
original reverse startup sentinel paint on the preserved exterior
are transported by the actual cue's Nav-word and payload equality. -/
theorem texActualCueNavLowEdgeOfCustodyMaterial {a p : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (A1 producerHead : Int) (width slots : Nat) (wp : 0<width)
    (startup reset cue : Int→Fin (2*TexSelectedAllocatorFullA p a))
    (producerPose : producerHead=A1+Int.ofNat (slots*width-1))
    (flag : ∀ i<slots*width,stationarySlotPayload (by decide : 0<2) (startup (producerHead-Int.ofNat i))=
      if i=width-1 then (1:Fin 2) else 0)
    (startupLow : ∀ j<slots,∀ t<width,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (startup (A1+Int.ofNat (j*width+t)))))=decide (t=0))
    (resetLowEdge : ∀ i<width,let w:=reset (A1+Int.ofNat i)
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))=decide (i=0) ∧
      stationarySlotPayload (by decide : 0<2) w=(if i+1=width then (1:Fin 2) else 0))
    (resetExterior : ∀ z,A1+Int.ofNat width≤z → reset z=startup z)
    (cueFlag : ∀ z,stationarySlotPayload (by decide : 0<2) (cue z)=stationarySlotPayload (by decide : 0<2) (reset z))
    (cueNav : ∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (cue z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (reset z)) :
    ∀ j<slots,∀ t<width,let z:=A1+Int.ofNat (j*width+t)
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (cue z)))=decide (t=0) ∧
      stationarySlotPayload (by decide : 0<2) (cue z)=
        (if j=0 then if t+1=width then (1:Fin 2) else 0 else if j+1=slots ∧ t=0 then 1 else 0) :=by
  intro j hj t ht z
  rw [cueFlag z,cueNav z]
  by_cases zero : j=0
  · subst j
    have zeroAddr : z=A1+Int.ofNat t:=by
      change A1+Int.ofNat (0*width+t)=A1+Int.ofNat t
      rw [Nat.zero_mul,Nat.zero_add]
    rw [zeroAddr,ite_eq_left (rfl : (0:Nat)=0)]
    exact resetLowEdge t ht
  · have widthLe : width≤j*width :=by
      have h:=Nat.mul_le_mul_right width (Nat.pos_of_ne_zero zero)
      simpa only [Nat.one_mul] using h
    have outside : A1+Int.ofNat width≤z:=by
      change A1+Int.ofNat width≤A1+Int.ofNat (j*width+t)
      exact Int.add_le_add_left (Int.ofNat_le.mpr (widthLe.trans (Nat.le_add_right _ _))) _
    rw [resetExterior z outside]
    refine ⟨startupLow j hj t ht,?_⟩
    let offset:=j*width+t
    let len:=slots*width
    let i:=len-1-offset
    have next : j*width+width=(j+1)*width :=by rw [Nat.add_mul,Nat.one_mul]
    have offsetLt : offset<len :=by
      have part : offset<(j+1)*width :=by rw [←next]; dsimp [offset]; omega
      exact part.trans_le (Nat.mul_le_mul_right width (Nat.succ_le_of_lt hj))
    have iLt : i<len:=by dsimp [i]; omega
    have sum : i+offset=len-1 :=by dsimp [i]; omega
    have sameAddr : producerHead-Int.ofNat i=z:=by
      rw [producerPose]
      change A1+Int.ofNat (len-1)-Int.ofNat i=A1+Int.ofNat offset
      simp only [Int.ofNat_eq_natCast]
      omega
    have matchFlag : i=width-1 ↔ j+1=slots ∧ t=0 :=by
      constructor
      · intro eq
        have atLast : j+1=slots :=by
          by_contra no
          have lt : j+2≤slots:=by omega
          have prodLe : (j+2)*width≤len:=Nat.mul_le_mul_right width lt
          have twice : (j+2)*width=j*width+width+width:=by
            rw [show j+2=(j+1)+1 by omega,Nat.add_mul,Nat.one_mul,←next]
          have exactLen : len=offset+width:=by omega
          change len=j*width+t+width at exactLen
          rw [twice] at prodLe
          omega
        have lenEq : len=j*width+width:=by
          change slots*width=j*width+width
          rw [←atLast,←next]
        have atLow : t=0:=by dsimp [offset] at sum; omega
        exact ⟨atLast,atLow⟩
      · rintro ⟨atLast,atLow⟩
        have lenEq : len=j*width+width:=by
          change slots*width=j*width+width
          rw [←atLast,←next]
        dsimp [offset] at sum
        omega
    rw [←sameAddr,flag i iLt,ite_eq_right zero]
    by_cases hit : j+1=slots ∧ t=0
    · rw [ite_eq_left (matchFlag.mpr hit),ite_eq_left hit]
    · rw [ite_eq_right (fun eq=>hit (matchFlag.mp eq)),ite_eq_right hit]

end TwoTapes.Physical.Preparation
