module
public import WindowTexActualInitialSignedStationaryGeometryMaterial
public import WindowTexActualSelectedTrailingAndInitialWindowMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact selected trailing28 signed source and write grants,
including actual natural leading and trailing coordinate
witnesses inside D, the independently owned W stage, and a
real paid scalar cap. No assumed signed endpoint or chart. -/
theorem texActualEnlargedTrailing28GrantsMaterial
    (A1 Dp : Int) (K N m L q used : Nat) (Kroom : 8≤K) (mp : 0<m)
    (layout : L=(N+2)*m) (lower : 2*L≤q+m) (upper : q≤2*L+m)
    (fit : used≤m) (reverse : Bool)
    (ownsA ownsB writesA writesB : Int→Prop)
    (parentA : ∀ i<K*L,ownsA (A1+Int.ofNat i) ∧ writesA (A1+Int.ofNat i))
    (parentB : ∀ z,Dp≤z→z≤Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m) → ownsB z∧writesB z) :
    let mark:=Dp+Int.ofNat q
    let trailing:=signedRulerAddress mark (texWindowTemplateBMotion (!reverse)) (3*m)
    let leading:=texWindowTemplateBAddress reverse trailing (6*m)
    let W:=Dp+Int.ofNat (4*L+1)
    (∃ i≤4*L,trailing=Dp+Int.ofNat i) ∧
    (∃ j≤4*L,leading=Dp+Int.ofNat j ∧ (q+1)+6*m+1+(4*(6*m+1)+(4*L-j+2))≤26*L) ∧
    (∀ i≤6*m,ownsA (A1+Int.ofNat i) ∧ writesA (A1+Int.ofNat i)) ∧
    (∀ i≤q,ownsB (Dp+Int.ofNat i)) ∧
    (∀ i≤3*m,ownsB (signedRulerAddress mark (texWindowTemplateBMotion (!reverse)) i)) ∧
    (∀ i≤6*m,ownsB (texWindowTemplateBAddress reverse trailing i)) ∧
    (∀ i≤4*L+1,ownsB (Dp+Int.ofNat i)) ∧ writesB trailing ∧
    (∀ i≤6*m,ownsB (W+Int.ofNat i) ∧ writesB (W+Int.ofNat i)) := by
  intro mark trailing leading W
  obtain ⟨qCap,_,_,stroke,source⟩:=texActualInitialSignedStationaryGeometryMaterial
    Dp (N+2) m L q used (by omega) mp layout lower upper fit reverse
  have twice : 2*m≤L := by
    rw [layout]
    exact Nat.mul_le_mul_right m (by omega)
  have windowRoom : 6*m<K*L := by
    have h : 8*m≤K*L := (Nat.mul_le_mul_right m Kroom).trans (Nat.mul_le_mul_left K (by omega))
    omega
  have address (z : Int) (lo : Dp≤z) (hi : z≤Dp+Int.ofNat (4*L)) :
      ∃ i≤4*L,z=Dp+Int.ofNat i := by
    let i:=(z-Dp).toNat
    have cast : (i:Int)=z-Dp := Int.toNat_of_nonneg (by omega)
    have iCap : i≤4*L := by
      apply Int.ofNat_le.mp
      change z≤Dp+((4*L:Nat):Int) at hi
      rw [cast]
      omega
    exact ⟨i,iCap,by change z=Dp+(i:Int); rw [cast]; omega⟩
  have bRoom : Dp+Int.ofNat (4*L)≤W+Int.ofNat (6*m) := by dsimp [W]; omega
  have tr : Dp≤trailing ∧ trailing≤Dp+Int.ofNat (4*L) := stroke (3*m) le_rfl
  have le : Dp≤leading ∧ leading≤Dp+Int.ofNat (4*L) := source (6*m) le_rfl
  obtain ⟨j,jCap,jPose⟩:=address leading le.1 le.2
  have cost : (q+1)+6*m+1+(4*(6*m+1)+(4*L-j+2))≤26*L := by omega
  refine ⟨address trailing tr.1 tr.2,⟨j,jCap,jPose,cost⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i h
    exact parentA i (h.trans_lt windowRoom)
  · intro i h
    exact (parentB _ (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _)))
      ((Int.add_le_add_left (Int.ofNat_le.mpr (h.trans qCap)) Dp).trans bRoom)).1
  · intro i h
    exact (parentB _ (stroke i h).1 ((stroke i h).2.trans bRoom)).1
  · intro i h
    exact (parentB _ (source i h).1 ((source i h).2.trans bRoom)).1
  · intro i h
    exact (parentB _ (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))) (by dsimp [W]; omega)).1
  · exact (parentB _ tr.1 (tr.2.trans bRoom)).2
  · intro i h
    have lo : Dp≤W+Int.ofNat i := by dsimp [W]; omega
    have hi : W+Int.ofNat i≤Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m) := by
      dsimp [W]
      exact Int.add_le_add_left (Int.ofNat_le.mpr h) _
    exact parentB _ lo hi

end TwoTapes.Physical.Preparation
