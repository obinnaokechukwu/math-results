module
public import WindowTexOriginalActualSignReserveSeparation
public import WindowTexActualSelectedFullStartupRawTable
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The previously native compact geometric specialization cannot
support the original W-high route at logical k=1: its old local
arena has only 3m cells. This is a concrete source-layout hold,
not a contradiction in the manuscript's O_k(m) local area. -/
theorem texActualOldOneLaneLocalArenaObstructionMaterial (W : Int) (m : Nat) (mp : 0<m) :
    ¬ W+Int.ofNat (6*m)<W+Int.ofNat ((1+2)*m)-2 := by
  simp only [Int.ofNat_eq_natCast,Int.natCast_mul]
  omega

/-- Enlarge physical reserving blocks only, leaving logical lane
count k unchanged. Actual native sign reserve geometry applies
with n=k+10. The whole recursive child's B rectangle fits in
the same enlarged S=n+15 parent coefficient, including the
smallest arity-two recursion and zero-exponent child. -/
theorem texActualEnlargedLocalArenaGeometryMaterial (Bp : Int) (k K s u m L j : Nat)
    (kp : 0<k) (lane : j<k) (mp : 0<m) (up : 0<u) (uScale : u≤2*m)
    (two : 2*m≤L) (header : s+1≤L) :
    let n:=k+10
    let S:=n+15
    let W:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
    let B0:=W+Int.ofNat ((n+1)*m-1)
    let Bc:=W+Int.ofNat ((n+2)*m)
    let ALo:=Bc-2-Int.ofNat (u-1)
    let sign:=W+Int.ofNat (8*m+1+j)
    Bc=B0+Int.ofNat (m+1) ∧ W+Int.ofNat (6*m)<Bc-2 ∧
    W+Int.ofNat (8*m)<sign ∧ sign<B0 ∧ sign<ALo ∧ sign<Bc-1 ∧
    Bc+Int.ofNat (S*m)≤Bp+Int.ofNat (S*L) ∧
    texActualSelectedFullStartupRawModeCount n K=texActualSelectedFullStartupRawModeCount k K+40 := by
  intro n S W B0 Bc ALo sign
  have span : (n+2)*m=(n+1)*m+m := by
    change (n+1+1)*m=_
    rw [Nat.succ_mul]
  have nonzero : 0<(n+1)*m := Nat.mul_pos (by omega) mp
  have bPose : Bc=B0+Int.ofNat (m+1) := by
    change W+Int.ofNat ((n+2)*m)=W+Int.ofNat ((n+1)*m-1)+Int.ofNat (m+1)
    rw [span]
    simp only [Int.ofNat_eq_natCast,Int.natCast_sub (by omega : 1≤(n+1)*m)]
    omega
  have enough : 10+k≤n := by dsimp [n]; omega
  have reserve:=texOriginalActualSignReserveSeparation W n m k u j mp enough lane up uScale
  have lower : 13*m≤(n+2)*m := Nat.mul_le_mul_right m (by dsimp [n]; omega)
  have mirror : W+Int.ofNat (6*m)<Bc-2 := by
    change W+Int.ofNat (6*m)<W+Int.ofNat ((n+2)*m)-2
    have h : Int.ofNat (13*m)≤Int.ofNat ((n+2)*m) := Int.ofNat_le.mpr lower
    simp only [Int.ofNat_eq_natCast,Int.natCast_mul] at h ⊢
    omega
  have bands : n+2+S≤2*(n+9) := by dsimp [S]; omega
  have product : (n+2+S)*m≤(n+9)*L := calc
    _≤(2*(n+9))*m := Nat.mul_le_mul_right m bands
    _=(n+9)*(2*m) := by ac_rfl
    _≤(n+9)*L := Nat.mul_le_mul_left (n+9) two
  have rectangle : s+4*L+1+(n+2)*m+S*m≤S*L := by
    have sum : (n+2+S)*m=(n+2)*m+S*m := Nat.add_mul _ _ _
    rw [sum] at product
    have price : S*L=(n+9)*L+6*L := by
      change (n+15)*L=_
      rw [show n+15=n+9+6 by omega,Nat.add_mul]
    rw [price]
    omega
  have rect : Bc+Int.ofNat (S*m)≤Bp+Int.ofNat (S*L) := by
    have h : Int.ofNat (s+4*L+1+(n+2)*m+S*m)≤Int.ofNat (S*L) := Int.ofNat_le.mpr rectangle
    change Bp+Int.ofNat s+Int.ofNat (4*L+1)+Int.ofNat ((n+2)*m)+Int.ofNat (S*m)≤Bp+Int.ofNat (S*L)
    simp only [Int.ofNat_eq_natCast,Int.natCast_add] at h ⊢
    omega
  have modeCount : texActualSelectedFullStartupRawModeCount n K=texActualSelectedFullStartupRawModeCount k K+40 := by
    unfold texActualSelectedFullStartupRawModeCount
    dsimp [n]
    omega
  exact ⟨bPose,mirror,reserve.1,reserve.2.1,reserve.2.2.1,reserve.2.2.2,rect,modeCount⟩

end TwoTapes.Physical.Preparation
