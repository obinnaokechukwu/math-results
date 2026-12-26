module
public import WindowTexActualInitialSignedStationaryGeometryMaterial
public import WindowTexActualSelectedClearStationaryAndReturnA1Material
import Lean.Elab.Tactic.Omega
public import WindowTexActualSelectedInitialWindowStageMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual measured incoming24's final one-past B landing
has a natural coordinate in D and its A landing lies in the
allocated parent slots. These give the true full clear6 span and
both ownership/read/write grants, including empty assignment.
No independent landing or coordinate is elected. -/
theorem texActualEnlargedClear6CoordinatesGrantsMaterial
    (A1 Dp : Int) (K N m L q used : Nat) (kp : 0<K) (mp : 0<m)
    (layout : L=(N+2)*m) (lower : 2*L≤q+m) (upper : q≤2*L+m)
    (fit : used≤m) (reverse : Bool)
    (ownsA ownsB writesB : Int→Prop)
    (parentA : ∀ i<K*L,ownsA (A1+Int.ofNat i))
    (station : ∀ i≤4*L,ownsB (Dp+Int.ofNat i) ∧ writesB (Dp+Int.ofNat i)) :
    let width:=K*m
    let A2:=A1+Int.ofNat width
    let start:=if N=0∨used=0 then Dp+Int.ofNat q
      else signedRulerAddress (Dp+Int.ofNat q) (texWindowTemplateBMotion reverse) (3*m+1)
    let landed:=texWindowTemplateBAddress reverse start (N*used)
    let span:=(N+1)*width
    A2+Int.ofNat (N*width)=A1+Int.ofNat span ∧
    (∀ i≤span,ownsA (A1+Int.ofNat i)) ∧
    ∃ j≤4*L,landed=Dp+Int.ofNat j ∧
      (∀ i≤4*L,ownsB (Dp+Int.ofNat i) ∧ writesB (Dp+Int.ofNat i)) ∧
      (4*L-j+1)+(4*L+1)+(span+1)≤(K+10)*L := by
  intro width A2 start landed span
  have wp : 0<width := Nat.mul_pos kp mp
  have total : (N+2)*width=K*L := by rw [layout]; dsimp [width]; ac_rfl
  have cap : span<K*L := by
    rw [←total]
    exact Nat.mul_lt_mul_of_pos_right (by omega : N+1<N+2) wp
  have pose : A2+Int.ofNat (N*width)=A1+Int.ofNat span := by
    have sum : width+N*width=span := by dsimp [span]; rw [Nat.add_mul,Nat.one_mul]; omega
    dsimp [A2]
    rw [Int.add_assoc]
    exact congrArg (fun z : Int=>A1+z) ((Int.ofNat_add_ofNat width (N*width)).trans (congrArg Int.ofNat sum))
  obtain ⟨_,_,source,_,_⟩:=texActualInitialSignedStationaryGeometryMaterial Dp (N+2) m L q used (by omega) mp layout lower upper fit reverse
  have nEq : N+2-2=N := by omega
  rw [nEq] at source
  have inside : Dp≤landed ∧ landed≤Dp+Int.ofNat (4*L) := source (N*used) le_rfl
  let j:=(landed-Dp).toNat
  have cast : (j:Int)=landed-Dp := Int.toNat_of_nonneg (by omega)
  have jCap : j≤4*L := by
    apply Int.ofNat_le.mp
    have top : landed≤Dp+((4*L:Nat):Int) := inside.2
    rw [cast]
    omega
  have jPose : landed=Dp+Int.ofNat j := by change landed=Dp+(j:Int); rw [cast]; omega
  have twice : 2*m≤L := by rw [layout]; exact Nat.mul_le_mul_right m (by omega)
  have bill : (4*L-j+1)+(4*L+1)+(span+1)≤(K+10)*L := by
    rw [Nat.add_mul]
    omega
  exact ⟨pose,fun i h=>parentA i (h.trans_lt cap),j,jCap,jPose,station,bill⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Current actual selected clear6 on the real incoming24 landing.
The signed one-past coordinate is computed from that landing; the
genuine inherited physical origin is read through actual protected
A custody, and original D left/high guide charts survive incoming
B echo. The full selected guide-clear runs even when used=0. -/
theorem texActualEnlargedClear6AtReachedMaterial {p a b k r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b))
    (entry : c.state=0) (A1 Dp : Int) (K N m L q used : Nat)
    (kp : 0<K) (mp : 0<m) (layout : L=(N+2)*m) (lower : 2*L≤q+m) (upper : q≤2*L+m)
    (fit : used≤m) (reverse : Bool)
    (priorA : Int→Fin (TexActualSuccessShiftA p a))
    (origin : ∀ i≤(N+1)*(K*m),texActualSelectedInitialSlotOriginMaterial h0 hN hw ha hA hp
      (priorA (A1+Int.ofNat i))=decide (i=0))
    (heldA : ∀ z,texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp (c.tapeA z)=
      texEpochIncomingSlotProtected hp (priorA z))
    (rightChart : ∀ i≤4*L,texEpochLaneGuideRead D hg (c.tapeB (Dp+Int.ofNat i)) (Fin.last k)=decide (i=4*L))
    (leftChart : ∀ i≤4*L,texEpochRecordLeftRead hg (c.tapeB (Dp+Int.ofNat i))=decide (i=0))
    (ownsA ownsB writesB : Int→Prop)
    (parentA : ∀ i<K*L,ownsA (A1+Int.ofNat i))
    (station : ∀ i≤4*L,ownsB (Dp+Int.ofNat i) ∧ writesB (Dp+Int.ofNat i)) :
    let width:=K*m
    let A2:=A1+Int.ofNat width
    let start:=if N=0∨used=0 then Dp+Int.ofNat q
      else signedRulerAddress (Dp+Int.ofNat q) (texWindowTemplateBMotion reverse) (3*m+1)
    let landed:=texWindowTemplateBAddress reverse start (N*used)
    let span:=(N+1)*width
    c.headA=A2+Int.ofNat (N*width) → c.headB=landed →
    ∃ j≤4*L,c.headB=Dp+Int.ofNat j ∧
    let T:=texActualSelectedClearStationaryAndReturnA1TableMaterial (b:=b) h0 hN hw ha hA hp D hg lane
    let seed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)
    let paid:=(4*L-j+1)+(4*L+1)+(span+1)
    let y:=run T seed paid
    TexEpochMeasuredBankCut T seed paid 5 ownsA ownsB ∧ paid≤(K+10)*L ∧
    y.headA=A1 ∧ y.headB=Dp ∧ y.tapeA=c.tapeA ∧
    (∀ i≤4*L,texEpochLaneGuideRead D hg (y.tapeB (Dp+Int.ofNat i)) lane.castSucc=false) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z) ∧
      texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z) ∧
      ∀ l : Fin (k+1),l≠lane.castSucc → texEpochLaneGuideRead D hg (y.tapeB z) l=texEpochLaneGuideRead D hg (c.tapeB z) l) ∧
    (∀ z,(∀ i≤4*L,z≠Dp+Int.ofNat i) → y.tapeB z=c.tapeB z) := by
  intro width A2 start landed span atA atB
  obtain ⟨pose,leaseA,j,jCap,jPose,leaseB,clock⟩:=texActualEnlargedClear6CoordinatesGrantsMaterial
    A1 Dp K N m L q used kp mp layout lower upper fit reverse ownsA ownsB writesB parentA station
  have trueA : c.headA=A1+Int.ofNat span := atA.trans pose
  have trueB : c.headB=Dp+Int.ofNat j := atB.trans jPose
  have trueOrigin (i : Nat) (h : i≤span) :
      texActualSelectedInitialSlotOriginMaterial h0 hN hw ha hA hp (c.tapeA (A1+Int.ofNat i))=decide (i=0) :=
    (texActualSelectedInitialSlotOriginFactorsMaterial h0 hN hw ha hA hp _ _ (heldA _)).trans (origin i h)
  obtain ⟨cut,rest⟩:=texActualSelectedClearStationaryAndReturnA1MeasuredMaterial h0 hN hw ha hA hp D hg lane
    c A1 Dp L j span jCap entry trueB trueA rightChart leftChart trueOrigin ownsA ownsB writesB leaseA leaseB
  exact ⟨j,jCap,trueB,cut,clock,rest⟩

end TwoTapes.Physical.Preparation
