module
public import WindowTexActualSelectedEnlargedFirstOrderReachMirrorMaterial
public import WindowTexActualFirstOrderFreshMirrorChartMaterial
public import WindowTexActualFirstOrderReachMirrorMaterial
public import WindowTexActualDetectorSelectedShortObserverFactors
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The measured sign-suffix approach on the enlarged physical
block geometry, retaining the same logical guide dimension. The selected actual
physical carrier. The old clean parent, actual cue result,
actual order's protected fields and B echo determine both
ruler charts. The local seed is precisely a view of the
reached order output, not an independent chosen tape. -/
theorem texActualSelectedAnyLaneReachMirrorMaterial {a b p k h : Nat}
    (G : (Fin (k+1)→Bool)≃Fin h) (hg : 0<h)
    (hp : 0<p) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a)
    (order : Configuration 13 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*b))
    (cueA : Int→Fin (2*TexSelectedAllocatorFullA p a))
    (A1 Dp Bc : Int) (L m q0 blocks : Nat) (mp : 0<m) (fit : m≤L)
    (layout : Bc=Dp+Int.ofNat (4*L+1+(blocks+2)*m))
    (room : Dp+Int.ofNat (4*L)<Bc-2) (qBound : q0≤4*L)
    (atA : order.headA=A1+Int.ofNat (m-1)) (atB : order.headB=Dp+Int.ofNat q0)
    (unique : ∀ z,Dp≤z → z≤Bc-2 → texEpochMirrorHighMarker G hg (order.tapeB z)=decide (z=Bc-2))
    (short : ∀ i<m,rulerLowBit (texActualDetectorFixedShortRead hp ha hA (cueA (A1+Int.ofNat i)))=decide (i=0))
    (protectedA : ∀ z,texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp (order.tapeA z)=
      texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp (cueA z))
    (ownsA ownsB : Int→Prop) (leaseA : ∀ i<m,ownsA (A1+Int.ofNat i))
    (leaseB : ∀ z,Dp≤z → z≤Bc-2 → ownsB z) :
    let c:=phaseSpliceView (0:Fin 2) order
    let span:=(Bc-2-order.headB).toNat
    let lowA:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
    let T:=texActualFirstOrderReachMirrorTableMaterial G hg lowA
    let paid:=m+span+1
    ReadOnlyBankRun T (phaseSpliceOldCfg 2 c) paid 3 A1 (Bc-2) ownsA ownsB ∧
    paid≤(blocks+7)*L := by
  intro c span lowA T paid
  have before : order.headB≤Bc-2 := by
    rw [atB]
    exact (Int.add_le_add_left (Int.ofNat_le.mpr qBound) Dp).trans room.le
  have cast : (span:Int)=Bc-2-order.headB := Int.toNat_of_nonneg (by omega)
  have exactEnd : order.headB+Int.ofNat span=Bc-2 := by
    change order.headB+(span:Int)=_
    rw [cast]
    omega
  have actualShort (i : Nat) (hi : i<m) : lowA (c.tapeA (A1+Int.ofNat i))=decide (i=0) :=
    ((texActualDetectorFixedShortLowHighFactors hp ha hA).1 _ _ (protectedA _)).trans (short i hi)
  have actualCue (i : Nat) (hi : i≤span) : texEpochMirrorHighMarker G hg (c.tapeB (c.headB+Int.ofNat i))=decide (i=span) := by
    change texEpochMirrorHighMarker G hg (order.tapeB (order.headB+Int.ofNat i))=decide (i=span)
    let z:=order.headB+Int.ofNat i
    have lo : Dp≤z := by dsimp [z]; rw [atB]; simp only [Int.ofNat_eq_natCast]; omega
    have upper : z≤Bc-2 := by
      have le : z≤order.headB+Int.ofNat span := Int.add_le_add_left (Int.ofNat_le.mpr hi) order.headB
      rw [exactEnd] at le
      exact le
    have iffEq : z=Bc-2 ↔ i=span := by
      rw [←exactEnd]
      dsimp [z]
      exact ⟨fun h=>Int.ofNat_inj.mp (Int.add_left_cancel h),fun h=>by rw [h]⟩
    exact (unique z lo upper).trans (decide_eq_decide.mpr iffEq)
  have actualLease (i : Nat) (hi : i≤span) : ownsB (c.headB+Int.ofNat i) := by
    change ownsB (order.headB+Int.ofNat i)
    apply leaseB
    · rw [atB]
      simp only [Int.ofNat_eq_natCast]
      omega
    · simp only [Int.ofNat_eq_natCast] at exactEnd ⊢
      omega
  have bank:=texActualFirstOrderReachMirrorMeasuredMaterial G hg lowA c rfl A1 m span mp atA
    actualShort actualCue ownsA ownsB leaseA actualLease
  have endC : c.headB+Int.ofNat span=Bc-2 := exactEnd
  rw [endC] at bank
  refine ⟨bank,?_⟩
  have mul : (blocks+2)*m≤(blocks+2)*L := Nat.mul_le_mul_left _ fit
  have layout' : Bc=Dp+Int.ofNat (4*L+1)+Int.ofNat ((blocks+2)*m) := by
    rw [layout]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add]
    omega
  have bound : span≤4*L+1+(blocks+2)*m-2 := by
    simp only [Int.ofNat_eq_natCast,Int.natCast_add] at exactEnd layout' atB
    omega
  have total : m+span+1≤4*L+(blocks+2)*m+m := by omega
  have total' : m+span+1≤4*L+(blocks+2)*L+L := by omega
  rw [Nat.add_mul] at total'
  change m+span+1≤(blocks+7)*L
  rw [Nat.add_mul]
  omega

end TwoTapes.Physical.Preparation
