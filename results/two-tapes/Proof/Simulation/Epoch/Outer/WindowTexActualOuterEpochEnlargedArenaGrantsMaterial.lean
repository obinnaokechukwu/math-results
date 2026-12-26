module
public import TwoTapes.Schedule
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Logical tracks remain k. The physical enlarged B frame has
n=k+10 and S=n+15, independently of E and the logical record.
This one outer radius covers both measured geometric phases
and the root recursive frame. -/
def texActualOuterEpochArenaRadiusMaterial (k K : Nat) : Nat :=
  K+((k+10)+15)+5

def TexActualOuterEpochArenaWithinMaterial (origin : Int) (arena N : Nat) (z : Int) : Prop :=
  origin-Int.ofNat (arena*N)≤z ∧ z≤origin+Int.ofNat (arena*N)

theorem texActualOuterEpochHeaderLengthMaterial (s : Nat) : s+1≤2^s :=by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [Nat.pow_succ]
    omega

/-- All actual phase grants from the same chosen epoch-size
arena. No lane-count change is used for logical commands. -/
theorem texActualOuterEpochEnlargedArenaGrantsMaterial (k K s : Nat) (D0 : Int) :
    let n:=k+10
    let S:=n+15
    let N:=2^s
    let arena:=texActualOuterEpochArenaRadiusMaterial k K
    let ownsA:=TexActualOuterEpochArenaWithinMaterial 0 arena N
    let ownsB:=TexActualOuterEpochArenaWithinMaterial D0 arena N
    (∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z) ∧
    (∀ i≤4*N,ownsB (D0+Int.ofNat i)) ∧
    (∀ i≤s+1,ownsB (D0-Int.ofNat i)) ∧
    (∀ z,0≤z → z<Int.ofNat (K*N) → ownsA z) ∧
    (∀ z,D0-Int.ofNat s≤z → z<D0-Int.ofNat s+Int.ofNat (S*N) → ownsB z) :=by
  intro n S N arena ownsA ownsB
  have four : 4≤arena:=by dsimp [arena,texActualOuterEpochArenaRadiusMaterial]; omega
  have three : 3≤arena:=by omega
  have one : 1≤arena:=by omega
  have KLe : K≤arena:=by dsimp [arena,texActualOuterEpochArenaRadiusMaterial]; omega
  have SLe : S≤arena:=by dsimp [S,n,arena,texActualOuterEpochArenaRadiusMaterial]; omega
  have coeff3 : Int.ofNat (3*N)≤Int.ofNat (arena*N):=Int.ofNat_le.mpr (Nat.mul_le_mul_right N three)
  have cast3 : Int.ofNat (3*N)=3*Int.ofNat N:=Int.natCast_mul _ _
  rw [cast3] at coeff3
  have coeff4 : Int.ofNat (4*N)≤Int.ofNat (arena*N):=Int.ofNat_le.mpr (Nat.mul_le_mul_right N four)
  have coeff1 : Int.ofNat N≤Int.ofNat (arena*N):=Int.ofNat_le.mpr (by
    have h:=Nat.mul_le_mul_right N one
    simpa only [Nat.one_mul] using h)
  have coeffK : Int.ofNat (K*N)≤Int.ofNat (arena*N):=Int.ofNat_le.mpr (Nat.mul_le_mul_right N KLe)
  have coeffS : Int.ofNat (S*N)≤Int.ofNat (arena*N):=Int.ofNat_le.mpr (Nat.mul_le_mul_right N SLe)
  have headLen : s+1≤N:=texActualOuterEpochHeaderLengthMaterial s
  have rangeNN : 0≤Int.ofNat (arena*N):=Int.natCast_nonneg _
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro z lo hi
    change (0:Int)-Int.ofNat (arena*N)≤z ∧ z≤0+Int.ofNat (arena*N)
    omega
  · intro i hi
    have bound : Int.ofNat i≤Int.ofNat (4*N):=Int.ofNat_le.mpr hi
    have nn : 0≤Int.ofNat i:=Int.natCast_nonneg i
    change D0-Int.ofNat (arena*N)≤D0+Int.ofNat i ∧ D0+Int.ofNat i≤D0+Int.ofNat (arena*N)
    omega
  · intro i hi
    have bound : Int.ofNat i≤Int.ofNat N:=Int.ofNat_le.mpr (hi.trans headLen)
    have nn : 0≤Int.ofNat i:=Int.natCast_nonneg i
    change D0-Int.ofNat (arena*N)≤D0-Int.ofNat i ∧ D0-Int.ofNat i≤D0+Int.ofNat (arena*N)
    omega
  · intro z lo hi
    change (0:Int)-Int.ofNat (arena*N)≤z ∧ z≤0+Int.ofNat (arena*N)
    omega
  · intro z lo hi
    have bs : Int.ofNat s≤Int.ofNat N:=Int.ofNat_le.mpr (by omega)
    have sn : 0≤Int.ofNat s:=Int.natCast_nonneg s
    change D0-Int.ofNat (arena*N)≤z ∧ z≤D0+Int.ofNat (arena*N)
    omega

end TwoTapes.Physical.Preparation
