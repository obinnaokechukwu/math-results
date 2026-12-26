module
public import WindowTexActualMovingFreshNextReadyMaterial
public import WindowTexCounterActualArbitrarySlotDecision
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Pure field composition for the attained first23 and fresh26
configurations. This does not assert either physical run; the final
actual continuation proof supplies both native measured runs. -/
theorem texActualMovingSuccessTransferFieldsMaterial {q p a b raw r k g : Nat}
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a) (hp:0<p)
    (F:TexSlotCounterLens (TexEpochRecordGuideSize r*b) raw)
    (D:(Fin (k+1)→Bool)≃Fin r) (hg:0<r) (lane:Fin k) (E:Fin p≃TexOriginalLogicalRecord k g)
    (c w:Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b))
    (o:Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b))
    (A1 W Bc ALo:Int) (m n u j K:Nat) (mp:0<m) (np:10≤n) (fit:u≤2*m) (Kp:8≤K)
    (atA:c.headA=A1+Int.ofNat (j*(K*m))) (atB:c.headB=W+Int.ofNat (6*m))
    (layout:Bc=W+Int.ofNat ((n+2)*m)) (arithHigh:ALo+Int.ofNat (u-1)=Bc-2)
    (wA:w.headA=A1+Int.ofNat ((j+1)*(K*m))) (rA:o.headA=w.headA) (rB:o.headB=W+Int.ofNat (6*m))
    (midValue:texSlotCounterValue u (fun i=>F.digit (w.tapeB (ALo+Int.ofNat i)))=j+1)
    (midFlag:stationarySlotPayload (by decide : 0<2) (w.tapeA c.headA)=(0:Fin 2))
    (midClear:texEpochRecordLeftRead hg (w.tapeB (W+Int.ofNat (7*m+1)))=false)
    (midOld:∀ v,stationarySlotOld (by decide : 0<2) (w.tapeA v)=stationarySlotOld (by decide : 0<2) (c.tapeA v))
    (midOff:∀ v,v≠c.headA → w.tapeA v=c.tapeA v)
    (midOutside:∀ v,v≠c.headB → v≠W+Int.ofNat (7*m+1) → (∀ i<u,v≠ALo+Int.ofNat i) → w.tapeB v=c.tapeB v)
    (rData:∀ v l,texEpochIncomingSlotDatum hp E (o.tapeA v) l=texEpochIncomingSlotDatum hp E (w.tapeA v) l)
    (rOff:∀ v,(∀ i≤4*m,v≠w.headA+Int.ofNat i) → o.tapeA v=w.tapeA v)
    (rOutside:∀ v,v≠W+Int.ofNat (6*m) → o.tapeB v=w.tapeB v)
    (rShort:∀ i<m,let v:=o.tapeA (w.headA+Int.ofNat i);rulerLowBit (texActualDetectorFixedShortRead hp ha hA v)=decide (i=0)∧rulerHighBit (texActualDetectorFixedShortRead hp ha hA v)=decide (i+1=m))
    (rCap:∀ i≤4*m,texEpochSlotOneWindowCap (o.tapeA (w.headA+Int.ofNat i))=decide (i=4*m))
    (rZero:∀ v,W+Int.ofNat (6*m)≤v → v≤Bc-2 → texEpochLaneGuideRead D hg (o.tapeB v) lane.castSucc=false)
    (midPaid freshPaid : Nat) (midBound:midPaid≤(n+K+12)*m) (freshBound:freshPaid≤(n+16)*m) :
    let S:=W+Int.ofNat (7*m+1)
    o.headA=A1+Int.ofNat ((j+1)*(K*m)) ∧ o.headB=W+Int.ofNat (6*m) ∧
    texSlotCounterValue u (fun i=>F.digit (o.tapeB (ALo+Int.ofNat i)))=j+1 ∧
    stationarySlotPayload (by decide : 0<2) (o.tapeA c.headA)=(0:Fin 2) ∧
    texEpochRecordLeftRead hg (o.tapeB S)=false ∧
    (∀ z,∀ l,texEpochIncomingSlotDatum hp E (o.tapeA z) l=texEpochIncomingSlotDatum hp E (c.tapeA z) l) ∧
    (∀ z,z≠c.headA → (∀ i≤4*m,z≠A1+Int.ofNat ((j+1)*(K*m))+Int.ofNat i) → o.tapeA z=c.tapeA z) ∧
    (∀ i<m,let v:=o.tapeA (o.headA+Int.ofNat i);rulerLowBit (texActualDetectorFixedShortRead hp ha hA v)=decide (i=0)∧rulerHighBit (texActualDetectorFixedShortRead hp ha hA v)=decide (i+1=m)) ∧
    (∀ i≤4*m,texEpochSlotOneWindowCap (o.tapeA (o.headA+Int.ofNat i))=decide (i=4*m)) ∧
    (∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-2 → texEpochLaneGuideRead D hg (o.tapeB z) lane.castSucc=false) ∧
    (∀ z,z≠W+Int.ofNat (6*m) → z≠S → (∀ i<u,z≠ALo+Int.ofNat i) → o.tapeB z=c.tapeB z) ∧
    midPaid+freshPaid≤(2*n+K+28)*m := by
  intro S
  have wWall : W+Int.ofNat (6*m)<S := by
    change W+Int.ofNat (6*m)<W+Int.ofNat (7*m+1)
    exact Int.add_lt_add_left (Int.ofNat_lt.mpr (by omega)) _
  have spanNat:12*m≤(n+2)*m:=Nat.mul_le_mul_right m (by omega)
  have aNat:7*m+1+(u-1)+3≤(n+2)*m:=by omega
  have aInt:Int.ofNat (7*m+1)+Int.ofNat (u-1)+3≤Int.ofNat ((n+2)*m):=by
    have cast : Int.ofNat (7*m+1)+Int.ofNat (u-1)+3=Int.ofNat (7*m+1+(u-1)+3) :=
      (congrArg (fun z : Int=>z+3) (Int.ofNat_add_ofNat (7*m+1) (u-1))).trans (Int.ofNat_add_ofNat _ _)
    rw [cast]
    exact Int.ofNat_le.mpr aNat
  have aLo:S<ALo:=by
    change W+Int.ofNat (7*m+1)<ALo
    rw [layout] at arithHigh
    omega
  have arithAway(i:Nat):ALo+Int.ofNat i≠W+Int.ofNat (6*m):=by
    have nn:(0:Int)≤Int.ofNat i:=Int.ofNat_le.mpr (Nat.zero_le _)
    omega
  have oldSlot(i:Nat)(_hi:i≤4*m):c.headA≠w.headA+Int.ofNat i:=by
    rw [atA,wA]
    have width:0<K*m:=Nat.mul_pos (by omega) mp
    have pos:Int.ofNat (K*m)>0:=Int.ofNat_lt.mpr width
    have nonneg:(0:Int)≤Int.ofNat i:=Int.ofNat_le.mpr (Nat.zero_le _)
    have stepCast : Int.ofNat ((j+1)*(K*m))=Int.ofNat (j*(K*m))+Int.ofNat (K*m) := by
      rw [Nat.succ_mul]
      exact (Int.ofNat_add_ofNat _ _).symm
    rw [stepCast]
    omega
  refine ⟨rA.trans wA,rB,?_,?_,?_,?_,?_,?_,?_,rZero,?_,?_⟩
  · rw [←midValue]
    apply texSlotCounterValueCongr
    intro i _hi
    rw [rOutside _ (arithAway i)]
  · rw [rOff _ oldSlot]
    exact midFlag
  · rw [rOutside _ (by omega)]
    exact midClear
  · intro v l
    rw [rData v l]
    exact texOriginalActualStageDatumFromOldA hp E l _ _ (midOld v)
  · intro v ne away
    exact (rOff v (by rw [wA]; exact away)).trans (midOff v ne)
  · intro i hi
    rw [rA]
    exact rShort i hi
  · intro i hi
    rw [rA]
    exact rCap i hi
  · intro v wallNe savedNe away
    exact (rOutside v wallNe).trans (midOutside v (by rw [atB]; exact wallNe) savedNe away)
  · rw [show (2*n+K+28)*m=(n+K+12)*m+(n+16)*m from by rw [←Nat.add_mul]; congr 1; omega]
    exact Nat.add_le_add midBound freshBound

end TwoTapes.Physical.Preparation
