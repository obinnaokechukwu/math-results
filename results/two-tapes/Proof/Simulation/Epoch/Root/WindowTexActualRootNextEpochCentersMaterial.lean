module
public import WindowTexActualVirtualRunBlockMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The actual completed epoch advances the next opening
centers by at most its own length. Doubling is the measured
master-ruler growth, so the next bound is 2N−1, not an assumed
fresh arrangement of virtual heads. -/
theorem texActualRootNextEpochCentersMaterial {k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (N cursor : Nat) (input output : TexActualVirtualRecordMaterial k g)
    (reports : List (Fin k→Fin g))
    (positive : 0<N)
    (actual : texActualVirtualRun source N cursor input=some (output,reports))
    (oldLo : ∀ j,-Int.ofNat (N-1)≤input.head j)
    (oldHi : ∀ j,input.head j≤Int.ofNat (N-1)) :
    (∀ j,-Int.ofNat (2*N-1)≤output.head j) ∧
    (∀ j,output.head j≤Int.ofNat (2*N-1)) :=by
  have bounds:= (texActualVirtualRunLengthAndHeadEnvelope source N cursor input output reports actual).2
  have castOld : Int.ofNat (N-1)=Int.ofNat N-1:=Int.ofNat_sub (by omega)
  have castNext : Int.ofNat (2*N-1)=2*Int.ofNat N-1:=by
    calc
      Int.ofNat (2*N-1)=Int.ofNat (2*N)-1:=Int.ofNat_sub (by omega : 1≤2*N)
      _=2*Int.ofNat N-1:=congrArg (fun z : Int=>z-1) (show Int.ofNat (2*N)=2*Int.ofNat N from Int.natCast_mul _ _)
  constructor
  · intro j
    have lo:=oldLo j
    have step:= (bounds j).1
    rw [castOld] at lo
    rw [castNext]
    omega
  · intro j
    have hi:=oldHi j
    have step:=(bounds j).2
    rw [castOld] at hi
    rw [castNext]
    omega

/-- Fixed-price charge of the actual positive closing banks.
The additive constants are charged explicitly against N≥1. -/
theorem texActualRootPositiveCloseLinearPriceMaterial (N k paid : Nat) (positive : 0<N)
    (measured : paid≤14*N+2+k*(18*N+3)+(3*N+2)) :
    paid≤(21+21*k)*N :=by
  have n1 : 1≤N:=positive
  have tail : 18*N+3≤21*N:=by omega
  have h:=Nat.mul_le_mul_left k tail
  calc
    paid ≤ 14*N+2+k*(18*N+3)+(3*N+2) := measured
    _ ≤ 21*N+k*(21*N) := by omega
    _ = (21+21*k)*N := by rw [Nat.add_mul,Nat.mul_comm 21 k,Nat.mul_assoc]

end TwoTapes.Physical.Preparation
