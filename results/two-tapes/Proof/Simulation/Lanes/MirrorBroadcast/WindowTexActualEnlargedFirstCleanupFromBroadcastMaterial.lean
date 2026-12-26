module
public import WindowTexActualSelectedFirstCleanupRewindMaterial
public import WindowTexActualSelectedBroadcast10AtReachedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual selected cleanup4 immediately on the reached broadcast
configuration. The real broadcast has preserved the physical nav
reader, hence its origin row chart is inherited from the attained
reflect endpoint. The exact existing two banks are run, including
both optional cleanup branches and the true width+1 rewind. -/
theorem texActualEnlargedFirstCleanupFromBroadcastMaterial {q p a b k r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lastLane : Bool)
    (x : Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b))
    (A1 : Int) (K m L : Nat) (mp : 0<m) (scale : 2*m≤L)
    (pose : x.headA=A1+Int.ofNat (K*m))
    (reflected : Int→Fin (TexActualSuccessShiftA p a))
    (origin : ∀ i≤K*m,texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
      (reflected (A1+Int.ofNat i))=decide (i=0))
    (navHeld : ∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (x.tapeA z)=
      texActualMovingStageNavReadMaterial hN hw ha hA hp (reflected z))
    (ownsA ownsB writesB : Int→Prop)
    (leaseA : ∀ i≤K*m,ownsA (A1+Int.ofNat i))
    (parkB : ownsB x.headB) (grant : lastLane=true → writesB x.headB) :
    let c:=phaseSpliceView (0:Fin 2) x
    let T:=texActualSelectedFirstCleanupRewindTableMaterial (b:=b) h0 hN hw ha hA hp D hg lastLane
    let seed:=phaseSpliceOldCfg 2 c
    let paid:=1+(K*m+1)
    let y:=run T seed paid
    TexEpochMeasuredBankCut T seed paid 3 ownsA ownsB ∧ paid≤(K+1)*L ∧
    y.headA=A1 ∧ y.headB=x.headB ∧ y.tapeA=x.tapeA ∧
    (∀ z,z≠x.headB → y.tapeB z=x.tapeB z) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB z)) ∧
    (lastLane=true → texEpochRecordLeftRead hg (y.tapeB x.headB)=false ∧
      ∀ j,texEpochLaneGuideRead D hg (y.tapeB x.headB) j=false) ∧
    (lastLane=false → y.tapeB=x.tapeB) := by
  intro c T seed paid y
  have liveOrigin (i : Nat) (hi : i≤K*m) :
      texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (c.tapeA (A1+Int.ofNat i))=decide (i=0) := by
    change texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (x.tapeA (A1+Int.ofNat i))=_
    unfold texActualRetainedOriginReadMaterial
    rw [navHeld]
    exact origin i hi
  obtain ⟨measured,rest⟩:=texActualSelectedFirstCleanupRewindMeasuredMaterial h0 hN hw ha hA hp D hg lastLane
    c rfl A1 (K*m) pose liveOrigin ownsA ownsB writesB leaseA parkB grant
  have mul : K*m≤K*L := Nat.mul_le_mul_left K (by omega)
  have bill : paid≤(K+1)*L := by
    dsimp [paid]
    rw [Nat.add_mul,Nat.one_mul]
    omega
  exact ⟨measured,bill,rest⟩

end TwoTapes.Physical.Preparation
