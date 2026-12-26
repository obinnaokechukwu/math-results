module
public import WindowTexActualInitialLaneInvariantMaterial
public import WindowTexActualMovingOrientedChildCaptureMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual first returned head q determines the signed reflected W
source coordinate for every physical column. The short child moves
at most m and 2m≤L; the entire 6m+1 window therefore lies in the
actual whole parent stationary record. -/
theorem texActualFirstMovingWindowStationaryCoordinatesMaterial
    {k g : Nat} (entry out:TexActualVirtualRecordMaterial k g) (j:Fin k)
    (Dp:Int) (L m q:Nat) (fit:2*m≤L)
    (qCast:Int.ofNat q=Int.ofNat (2*L)+out.head j-entry.head j)
    (headBound:entry.head j-Int.ofNat m≤out.head j∧out.head j≤entry.head j+Int.ofNat m)
    (i:Nat) (hi:i≤6*m) :
    let reverse:=texActualInitialLaneReverseMaterial L q
    let z:=texWindowTemplateBAddress reverse (texActualInitialLaneTrailingAtMaterial Dp m L q) i
    ∃ t≤4*L,z=Dp+Int.ofNat t ∧
      texActualFixedRecordCoordinate entry L t j=texActualOrientedWindowColumnMaterial (out.head j) m reverse i :=by
  intro reverse z
  have qEq:=qCast
  have bounds:=headBound
  simp only [Int.ofNat_eq_natCast,Int.natCast_mul] at qEq bounds
  have fitZ:Int.ofNat (2*m)≤Int.ofNat L:=Int.ofNat_le.mpr fit
  simp only [Int.ofNat_eq_natCast,Int.natCast_mul] at fitZ
  have signed : z=if reverse then Dp+Int.ofNat q+Int.ofNat (3*m)-Int.ofNat i
      else Dp+Int.ofNat q-Int.ofNat (3*m)+Int.ofNat i :=by
    unfold z texActualInitialLaneTrailingAtMaterial
    change texWindowTemplateBAddress reverse
      (signedRulerAddress (Dp+Int.ofNat q) (texWindowTemplateBMotion (!reverse)) (3*m)) i=_
    cases reverse with
    | false =>
      simp [signedRulerAddress,texWindowTemplateBMotion,texWindowTemplateBAddress,Motion.delta]
      exact (sub_eq_add_neg _ _).symm
    | true =>
      simp [signedRulerAddress,texWindowTemplateBMotion,texWindowTemplateBAddress,Motion.delta]
  have nonneg : 0≤z-Dp:=by
    rw [signed]
    split <;> simp only [Int.ofNat_eq_natCast,Int.natCast_mul] <;> omega
  have upper : z-Dp≤Int.ofNat (4*L):=by
    rw [signed]
    split <;> simp only [Int.ofNat_eq_natCast,Int.natCast_mul] <;> omega
  let t:=(z-Dp).toNat
  have cast:Int.ofNat t=z-Dp:=Int.toNat_of_nonneg nonneg
  have cast' : (t:Int)=z-Dp:=cast
  have cap:t≤4*L:=Int.ofNat_le.mp (by rw [cast']; exact upper)
  have atT:z=Dp+Int.ofNat t:=by rw [cast]; omega
  refine ⟨t,cap,atT,?_⟩
  unfold texActualFixedRecordCoordinate texActualOrientedWindowColumnMaterial
  rw [cast,signed]
  by_cases h:reverse=true <;> simp [h,Int.ofNat_eq_natCast] <;> omega

end TwoTapes.Physical.Preparation
