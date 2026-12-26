module
public import WindowTexActualSelectedArithmeticScaleMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual original parent frame rectangles imply every lease
of the selected initial-stage bank, including the complete child
radius on A and the real short B strip. The stage uses the original
parent Bp, not the post-header stripe start. -/
theorem texActualSelectedFirstStageFrameLeaseMaterial
    (s k K SB : Nat) (positive : 0<s) (room : 8≤K)
    (A1 Bp : Int) (ownsA ownsB writesA writesB : Int→Prop) :
    let L:=2^s
    let m:=2^texShortExponent s
    let B0:=Bp+Int.ofNat s+Int.ofNat (4*L+1+((k+1)*m-1))
    let Bc:=Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+2)*m)
    (s+4*L+1+(k+2)*m≤SB*L) →
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat (SB*L) → ownsB z∧writesB z) →
    0<m ∧ m≤L ∧ B0+Int.ofNat (m-1)=Bc-2 ∧ Bp≤Bc-2 ∧
    (∀ i≤4*m,ownsA (A1+Int.ofNat i)∧writesA (A1+Int.ofNat i)) ∧
    (∀ i<m,ownsB (B0+Int.ofNat i)) ∧
    (∀ z,Bp≤z → z≤Bc-2 → ownsB z) ∧
    (∀ i≤s,ownsB (Bp+Int.ofNat i)) ∧
    ∀ i≤s+4*L,ownsB (Bp+Int.ofNat i) := by
  intro L m B0 Bc bRoom aRect bRect
  have mp : 0<m:=Nat.two_pow_pos _
  have Lp : 0<L:=Nat.two_pow_pos _
  have fit : m≤L := by
    change 2^texShortExponent s≤2^s
    exact Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le _ _)
  have abase : 4*m≤4*L := Nat.mul_le_mul_left 4 fit
  have longer : 4*L<K*L := Nat.mul_lt_mul_of_pos_right (by omega) Lp
  have tilePos : 0<(k+1)*m := Nat.mul_pos (by omega) mp
  have tiles : (k+2)*m=(k+1)*m+m := by
    change (k+1+1)*m=_
    rw [Nat.add_mul,Nat.one_mul]
  have inner : ((k+1)*m-1)+(m-1)+2=(k+2)*m := by rw [tiles]; omega
  have edge : B0+Int.ofNat (m-1)=Bc-2 := by
    change Bp+Int.ofNat s+Int.ofNat (4*L+1+((k+1)*m-1))+Int.ofNat (m-1)=
      Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+2)*m)-2
    have cast:=congrArg Int.ofNat inner
    simp only [Int.ofNat_eq_natCast,Int.natCast_add] at cast ⊢
    omega
  have bSpan : Bp≤Bc-2 := by
    change Bp≤Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+2)*m)-2
    simp only [Int.ofNat_eq_natCast,Int.natCast_add]
    omega
  have bEnd : Bc≤Bp+Int.ofNat (SB*L) := by
    change Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+2)*m)≤Bp+Int.ofNat (SB*L)
    have cast:=Int.ofNat_le.mpr bRoom
    simp only [Int.ofNat_eq_natCast,Int.natCast_add] at cast ⊢
    omega
  have slotGrant (i : Nat) (hi : i≤4*m) : ownsA (A1+Int.ofNat i)∧writesA (A1+Int.ofNat i) := by
    have bound : i<K*L := hi.trans_lt (abase.trans_lt longer)
    apply aRect
    · simp only [Int.ofNat_eq_natCast]
      omega
    · have cast:=Int.ofNat_lt.mpr bound
      simp only [Int.ofNat_eq_natCast] at cast ⊢
      omega
  have bGrant (i : Nat) (hi : i≤s+4*L) : ownsB (Bp+Int.ofNat i) := by
    have bound : i<SB*L := by omega
    have lo : Bp≤Bp+Int.ofNat i := by
      simp only [Int.ofNat_eq_natCast]
      omega
    have hi' : Bp+Int.ofNat i<Bp+Int.ofNat (SB*L) := by
      have cast:=Int.ofNat_lt.mpr bound
      simp only [Int.ofNat_eq_natCast] at cast ⊢
      omega
    exact (bRect _ lo hi').1
  refine ⟨mp,fit,edge,bSpan,slotGrant,?_,?_,?_,bGrant⟩
  · intro i hi
    have below : B0+Int.ofNat i≤Bc-2 := by
      rw [←edge]
      have cast:=Int.ofNat_le.mpr (show i≤m-1 by omega)
      simp only [Int.ofNat_eq_natCast] at cast ⊢
      omega
    have above : Bp≤B0+Int.ofNat i := by
      change Bp≤Bp+Int.ofNat s+Int.ofNat (4*L+1+((k+1)*m-1))+Int.ofNat i
      simp only [Int.ofNat_eq_natCast]
      omega
    exact (bRect _ above (by omega)).1
  · intro z lo hi
    exact (bRect z lo (by omega)).1
  · intro i hi
    exact bGrant i (by omega)

end TwoTapes.Physical.Preparation
