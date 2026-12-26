module
public import WindowTexActualInitialLaneInvariantMaterial
public import WindowTexActualSuccessfulShiftReachesNextChartMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual initially broadcast incoming suffix for each ordinary moving
slot lies in the original stationary 4L+1 record. Its signed physical address
is the original returned center's future W suffix (actual lane displacement).
No new glyph or data is selected. -/
theorem texActualInitialFutureIncomingStationaryCoordinateMaterial
    {k g:Nat} (entry out:TexActualVirtualRecordMaterial k g) (l:Fin k)
    (Dp:Int) (L m N q d i:Nat) (scale:L=(N+2)*m) (dLive:d<N)
    (qCast:Int.ofNat q=Int.ofNat (2*L)+out.head l-entry.head l)
    (headBound:entry.head l-Int.ofNat m≤out.head l∧out.head l≤entry.head l+Int.ofNat m)
    (usedFit:texActualInitialLaneUsedMaterial L q≤m) (active:i<texActualInitialLaneUsedMaterial L q) :
    let sign:=texActualInitialLaneReverseMaterial L q
    let used:=texActualInitialLaneUsedMaterial L q
    let z:=texWindowTemplateBAddress sign (texActualInitialLaneIncomingStartMaterial Dp N m L q) (d*used+i)
    ∃ t≤4*L,z=Dp+Int.ofNat t∧
      texActualFixedRecordCoordinate entry L t l=
        texActualSignedWindowColumnMaterial out.head (fun _=>sign) m (6*m+1+d*used+i) l :=by
  intro sign used z
  have up:0<used:=by omega
  have np:0<N:=by omega
  have positive:¬(N=0∨texActualInitialLaneUsedMaterial L q=0):=by
    intro h
    rcases h with h|h
    · omega
    · exact (Nat.ne_of_gt up) h
  have signed:z=if sign then Dp+Int.ofNat q-Int.ofNat (3*m+1+d*used+i)
      else Dp+Int.ofNat q+Int.ofNat (3*m+1+d*used+i):=by
    unfold z texActualInitialLaneIncomingStartMaterial
    rw [ite_eq_right positive]
    change texWindowTemplateBAddress sign
      (signedRulerAddress (Dp+Int.ofNat q) (texWindowTemplateBMotion sign) (3*m+1)) (d*used+i)=_
    cases sign with
    | false =>
      simp [signedRulerAddress,texWindowTemplateBMotion,texWindowTemplateBAddress,Motion.delta]
      omega
    | true =>
      simp [signedRulerAddress,texWindowTemplateBMotion,texWindowTemplateBAddress,Motion.delta]
      omega
  have step:d*used+i<(d+1)*used:=by rw [Nat.add_mul,Nat.one_mul]; omega
  have stepCap:(d+1)*used≤N*m:=(Nat.mul_le_mul_left _ usedFit).trans (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt dLive))
  have span:3*m+1+d*used+i≤L+m:=by
    rw [Nat.add_mul] at scale
    omega
  have Lroom:2*m≤L:=by rw [Nat.add_mul] at scale; omega
  have spanZ:Int.ofNat (3*m+1+d*used+i)≤Int.ofNat (L+m):=Int.ofNat_le.mpr span
  have roomZ:Int.ofNat (2*m)≤Int.ofNat L:=Int.ofNat_le.mpr Lroom
  have qEq:=qCast
  have bound:=headBound
  simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul] at spanZ roomZ qEq bound
  have nonneg:0≤z-Dp:=by
    rw [signed]
    split <;> simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul] <;> omega
  have upper:z-Dp≤Int.ofNat (4*L):=by
    rw [signed]
    split <;> simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul] <;> omega
  let t:=(z-Dp).toNat
  have cast:Int.ofNat t=z-Dp:=Int.toNat_of_nonneg nonneg
  have cap:t≤4*L:=Int.ofNat_le.mp (by change Int.ofNat t≤Int.ofNat (4*L); rw [cast]; exact upper)
  have atT:z=Dp+Int.ofNat t:=by rw [cast]; omega
  refine ⟨t,cap,atT,?_⟩
  unfold texActualFixedRecordCoordinate texActualSignedWindowColumnMaterial
  rw [cast,signed]
  by_cases h:sign=true <;> simp [h,Int.ofNat_eq_natCast] <;> omega

end TwoTapes.Physical.Preparation
