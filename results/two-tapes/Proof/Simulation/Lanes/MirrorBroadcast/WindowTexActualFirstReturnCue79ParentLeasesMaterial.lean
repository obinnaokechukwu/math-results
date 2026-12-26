module
public import WindowTexActualSelectedFirstStageFrameLeaseMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

private theorem texActualCue79BLeaseCoordinatesMaterial
    (Bp B0 Bc Dp Dleft limit : Int) (m e L : Nat)
    (fit : m≤L) (bSpan : Bp≤Bc-2) (dpLow : Bp≤Dp)
    (stationRoom : Dp+Int.ofNat (4*L+1)≤Bc-2)
    (leftEq : Dleft=Dp+Int.ofNat (2*L)-Int.ofNat (2*m))
    (edge : B0+Int.ofNat (m-1)=Bc-2)
    (top : Bc+Int.ofNat e+Int.ofNat (4*m)<limit)
    (ownsB writesB : Int→Prop)
    (bRect : ∀ z,Bp≤z → z<limit → ownsB z∧writesB z) :
    (∀ i≤2,ownsB (Bc-Int.ofNat i)) ∧
    (∀ i≤2,ownsB (B0+Int.ofNat (m-1)+Int.ofNat i)) ∧
    (∀ i≤e,ownsB (Bc+Int.ofNat i)) ∧
    (∀ i≤4*m,ownsB (Bc+Int.ofNat e+Int.ofNat i)) ∧
    (∀ z,Bp≤z → z≤Bc → ownsB z) ∧
    (∀ i≤4*L,ownsB (Dp+Int.ofNat i)∧writesB (Dp+Int.ofNat i)) ∧
    (∀ i≤4*m,writesB (Dleft+Int.ofNat i)) ∧ writesB (Bc-2) := by
  have cap : Bc<limit := by
    simp only [Int.ofNat_eq_natCast] at top
    omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    refine (bRect _ ?_ ?_).1
    · simp only [Int.ofNat_eq_natCast]; omega
    · simp only [Int.ofNat_eq_natCast]; omega
  · intro i hi
    rw [edge]
    refine (bRect _ ?_ ?_).1
    · simp only [Int.ofNat_eq_natCast]; omega
    · simp only [Int.ofNat_eq_natCast]; omega
  · intro i hi
    refine (bRect _ ?_ ?_).1
    · simp only [Int.ofNat_eq_natCast]; omega
    · simp only [Int.ofNat_eq_natCast] at top ⊢; omega
  · intro i hi
    refine (bRect _ ?_ ?_).1
    · simp only [Int.ofNat_eq_natCast]; omega
    · simp only [Int.ofNat_eq_natCast] at top ⊢; omega
  · intro z lo hi
    exact (bRect z lo (hi.trans_lt cap)).1
  · intro i hi
    apply bRect
    · simp only [Int.ofNat_eq_natCast]; omega
    · simp only [Int.ofNat_eq_natCast,Int.natCast_add] at stationRoom ⊢
      omega
  · intro i hi
    rw [leftEq]
    refine (bRect _ ?_ ?_).2
    · simp only [Int.ofNat_eq_natCast]; omega
    · simp only [Int.ofNat_eq_natCast,Int.natCast_add] at stationRoom ⊢
      omega
  · exact (bRect _ bSpan (by omega)).2

/-- Actual parent I1 rectangles imply every physical address grant
for the new first returned cap+cue bank, including the real
child header and complete record beyond Bc. The only mirror
write is Bc−2 and the entire stationary cue sweep is within
the original parent writesB rectangle. -/
theorem texActualFirstReturnCue79ParentLeasesMaterial
    (s k K : Nat) (positive : 0<s) (room : 8≤K)
    (A1 Bp : Int) (ownsA ownsB writesA writesB : Int→Prop) :
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let B0:=Bp+Int.ofNat s+Int.ofNat (4*L+1+((k+1)*m-1))
    let Bc:=Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+2)*m)
    let Dp:=Bp+Int.ofNat s
    let Dleft:=Dp+Int.ofNat (2*L)-Int.ofNat (2*m)
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((k+15)*L) → ownsB z∧writesB z) →
    0<m ∧ m≤L ∧ e≤m ∧ s≤L ∧
    Bc=B0+Int.ofNat (m+1) ∧ Bp≤Bc-2 ∧ Dp+Int.ofNat (4*L+1)≤Bc-2 ∧
    (∀ i≤4*m,ownsA (A1+Int.ofNat i)∧writesA (A1+Int.ofNat i)) ∧
    (∀ i≤2,ownsB (Bc-Int.ofNat i)) ∧
    (∀ i<m,ownsB (B0+Int.ofNat i)) ∧
    (∀ i≤2,ownsB (B0+Int.ofNat (m-1)+Int.ofNat i)) ∧
    (∀ i≤e,ownsB (Bc+Int.ofNat i)) ∧
    (∀ i≤4*m,ownsB (Bc+Int.ofNat e+Int.ofNat i)) ∧
    (∀ z,A1≤z → z≤A1+Int.ofNat (4*m) → ownsA z) ∧
    (∀ z,Bp≤z → z≤Bc → ownsB z) ∧
    (∀ i≤4*L,ownsB (Dp+Int.ofNat i)∧writesB (Dp+Int.ofNat i)) ∧
    (∀ i≤4*m,writesB (Dleft+Int.ofNat i)) ∧ writesB (Bc-2) := by
  intro L e m B0 Bc Dp Dleft aRect bRect
  have small (n : Nat) : n≤2^n := by
    induction n with
    | zero=>decide
    | succ n ih=>
      rw [Nat.pow_succ]
      have hp:=Nat.two_pow_pos n
      omega
  have mp : 0<m := Nat.two_pow_pos _
  have lp : 0<L := Nat.two_pow_pos _
  have fit : m≤L := Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le _ _)
  have he : e≤m := small _
  have hs : s≤L := small _
  have mulFit : k*m≤k*L := Nat.mul_le_mul_left k fit
  have expanded : (k+2)*m=k*m+2*m := Nat.add_mul k 2 m
  have spanExpand : (k+15)*L=k*L+15*L := Nat.add_mul k 15 L
  have bBound : s+4*L+1+(k+2)*m+e+4*m<(k+15)*L := by
    rw [expanded,spanExpand]
    omega
  have bRoom : s+4*L+1+(k+2)*m≤(k+15)*L := by omega
  obtain ⟨_mp,_fit,edge,bSpan,slotGrant,shortB,_corridor,_header,_station⟩:=
    texActualSelectedFirstStageFrameLeaseMaterial s k K (k+15) positive room A1 Bp ownsA ownsB writesA writesB bRoom aRect bRect
  have bPose : Bc=B0+Int.ofNat (m+1) := by
    have exactEdge : B0+Int.ofNat (m-1)=Bc-2 := edge
    simp only [Int.ofNat_eq_natCast,Int.natCast_sub (show 1≤m by omega),Int.natCast_add] at exactEdge ⊢
    omega
  have stationRoom : Dp+Int.ofNat (4*L+1)≤Bc-2 := by
    change Bp+Int.ofNat s+Int.ofNat (4*L+1)≤Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+2)*m)-2
    have mul : 2≤(k+2)*m := by rw [expanded]; omega
    simp only [Int.ofNat_eq_natCast,Int.natCast_add]
    omega
  have top : Bc+Int.ofNat e+Int.ofNat (4*m)<Bp+Int.ofNat ((k+15)*L) := by
    change Bp+Int.ofNat s+Int.ofNat (4*L+1+(k+2)*m)+Int.ofNat e+Int.ofNat (4*m)<_
    have cast:=Int.ofNat_lt.mpr bBound
    simp only [Int.ofNat_eq_natCast,Int.natCast_add] at cast ⊢
    omega
  have endA : A1+Int.ofNat (4*m)<A1+Int.ofNat (K*L) := by
    have fit4:=Nat.mul_le_mul_left 4 fit
    have longer : 4*L<K*L := Nat.mul_lt_mul_of_pos_right (by omega) lp
    have less:=Int.ofNat_lt.mpr (fit4.trans_lt longer)
    simp only [Int.ofNat_eq_natCast] at less ⊢
    omega
  have span : Bp≤Bc-2 := bSpan
  have edge' : B0+Int.ofNat (m-1)=Bc-2 := edge
  have dpLow : Bp≤Dp := by
    change Bp≤Bp+Int.ofNat s
    simp only [Int.ofNat_eq_natCast]
    omega
  obtain ⟨approach,caller,header,record,corridor,station,tuple,mirror⟩:=
    texActualCue79BLeaseCoordinatesMaterial Bp B0 Bc Dp Dleft (Bp+Int.ofNat ((k+15)*L)) m e L fit span dpLow
      stationRoom rfl edge' top ownsB writesB bRect
  refine ⟨mp,fit,he,hs,bPose,span,stationRoom,slotGrant,approach,shortB,caller,header,record,?_,corridor,station,tuple,mirror⟩
  intro z lo hi
  exact (aRect z lo (hi.trans_lt endA)).1

end TwoTapes.Physical.Preparation
