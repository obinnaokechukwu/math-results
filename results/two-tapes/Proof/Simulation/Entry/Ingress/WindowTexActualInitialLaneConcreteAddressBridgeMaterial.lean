module
public import WindowTexActualEnlargedLocalArenaGeometryMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Identify the actual selected enlarged lane's physical B0,
W and mirror with its native signed geometry. The short ruler
pose is a genuine actual input, not inferred merely from a
logical mark. No new coordinates or tape state are elected. -/
theorem texActualInitialLaneConcreteAddressBridgeMaterial
    (Bp Dp Bc B0 : Int) (k K s u m L j N q : Nat)
    (kp : 0<k) (lane : j<k) (mp : 0<m) (up : 0<u) (uScale : u≤2*m)
    (Kroom : 8≤K) (scale : L=(N+2)*m) (header : s+1≤L)
    (parentPose : Dp=Bp+Int.ofNat s)
    (layout : Bc=Dp+Int.ofNat (4*L+1+(k+10+2)*m))
    (shortHigh : B0+Int.ofNat (m-1)=Bc-2) :
    let n:=k+10
    let W:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
    let mirror:=W+Int.ofNat ((n+2)*m)-2
    let used:=if q<2*L then 2*L-q else q-2*L
    used≤m →
    2*m≤L ∧ K*m<K*L ∧ K*m≤(N+1)*(K*m) ∧
    W=Dp+Int.ofNat (4*L+1) ∧ Bc-2=mirror ∧
    Dp+Int.ofNat (4*L)<B0 ∧ W+Int.ofNat (6*m)<B0 ∧
    2*L≤q+m ∧ q≤2*L+m := by
  intro n W mirror used usedFit
  have two : 2*m≤L := by rw [scale]; exact Nat.mul_le_mul_right m (by omega)
  have wPose : W=Dp+Int.ofNat (4*L+1) := congrArg (fun z : Int=>z+Int.ofNat (4*L+1)) parentPose.symm
  have bcEq : Bc=W+Int.ofNat ((n+2)*m) := by
    rw [wPose,layout]
    dsimp [n]
    simp only [Int.add_assoc]
  have hPose : Bc-2=mirror := congrArg (fun z : Int=>z-2) bcEq
  have geo:=texActualEnlargedLocalArenaGeometryMaterial Bp k K s u m L j kp lane mp up uScale two header
  let B0' := W+Int.ofNat ((n+1)*m-1)
  have exactPose : W+Int.ofNat ((n+2)*m)=B0'+Int.ofNat (m+1) := geo.1
  have oldPose : Bc=B0+Int.ofNat (m+1) := by
    simp only [Int.ofNat_eq_natCast,Int.natCast_sub (by omega : 1≤m),Int.natCast_add] at shortHigh ⊢
    omega
  have fixed : B0=B0' := by
    rw [←bcEq,oldPose] at exactPose
    omega
  have loSign : W+Int.ofNat (8*m)<W+Int.ofNat (8*m+1+j) := geo.2.2.1
  have hiSign : W+Int.ofNat (8*m+1+j)<B0 := by rw [fixed]; exact geo.2.2.2.1
  have loW : Dp+Int.ofNat (4*L)<W := by rw [wPose]; exact Int.add_lt_add_left (Int.ofNat_lt.mpr (by omega)) Dp
  have sixEight : W+Int.ofNat (6*m)≤W+Int.ofNat (8*m) := Int.add_le_add_left (Int.ofNat_le.mpr (by omega)) W
  have wEight : W≤W+Int.ofNat (8*m) := Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
  have widthBelow : K*m<K*L := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have wide : K*m≤(N+1)*(K*m) := by simpa using Nat.mul_le_mul_right (K*m) (show 1≤N+1 by omega)
  refine ⟨two,widthBelow,wide,wPose,hPose,loW.trans (wEight.trans_lt (loSign.trans hiSign)),
    sixEight.trans_lt (loSign.trans hiSign),?_,?_⟩
  · dsimp [used] at usedFit
    split at usedFit <;> omega
  · dsimp [used] at usedFit
    split at usedFit <;> omega

end TwoTapes.Physical.Preparation
