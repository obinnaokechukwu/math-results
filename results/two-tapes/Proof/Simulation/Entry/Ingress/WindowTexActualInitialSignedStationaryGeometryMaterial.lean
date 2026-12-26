module
public import WindowTexWindowTemplateAdvance
public import WindowTexActualEnlargedLocalArenaGeometryMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact original signed incoming and trailing stationary
geometry. N counts ordinary slots 2..b−1; N=0 or used=0
takes the true literal no-move fresh branch. In the positive
branch every signed fresh-offset and each one-past assignment
position remains inside the stationary record. The opposite
trailing endpoint and every staged initial-window source
remain there as well. No sign-specific correlation is required;
both signed cases are proved. -/
theorem texActualInitialSignedStationaryGeometryMaterial
    (Dp : Int) (b m L q used : Nat) (bp : 2≤b) (mp : 0<m)
    (scale : L=b*m) (lower : 2*L≤q+m) (upper : q≤2*L+m)
    (usedFit : used≤m) (reverse : Bool) :
    let N:=b-2
    let mark:=Dp+Int.ofNat q
    let start:=if N=0∨used=0 then mark
      else signedRulerAddress mark (texWindowTemplateBMotion reverse) (3*m+1)
    let trailing:=signedRulerAddress mark (texWindowTemplateBMotion (!reverse)) (3*m)
    q≤4*L ∧
    (∀ i≤3*m+1,0<N→0<used→
      Dp≤signedRulerAddress mark (texWindowTemplateBMotion reverse) i ∧
      signedRulerAddress mark (texWindowTemplateBMotion reverse) i≤Dp+Int.ofNat (4*L)) ∧
    (∀ i≤N*used,Dp≤texWindowTemplateBAddress reverse start i ∧
      texWindowTemplateBAddress reverse start i≤Dp+Int.ofNat (4*L)) ∧
    (∀ i≤3*m,Dp≤signedRulerAddress mark (texWindowTemplateBMotion (!reverse)) i ∧
      signedRulerAddress mark (texWindowTemplateBMotion (!reverse)) i≤Dp+Int.ofNat (4*L)) ∧
    (∀ i≤6*m,Dp≤texWindowTemplateBAddress reverse trailing i ∧
      texWindowTemplateBAddress reverse trailing i≤Dp+Int.ofNat (4*L)) := by
  intro N mark start trailing
  have h2 : 2*m≤L := by
    rw [scale]
    exact Nat.mul_le_mul_right m bp
  have Nscale : N*m+2*m=L := by
    dsimp [N]
    rw [←Nat.add_mul,show b-2+2=b by omega,←scale]
  have Nused : N*used≤N*m := Nat.mul_le_mul_left N usedFit
  have big (positive : 0<N) : 3*m≤L := by
    rw [scale]
    exact Nat.mul_le_mul_right m (by dsimp [N] at positive; omega)
  have offsetBound (positive : 0<N) : 3*m+1+N*used+m≤2*L := by
    have h:=big positive
    omega
  have qcap : q≤4*L := by omega
  refine ⟨qcap,?_,?_,?_,?_⟩
  · intro i hi pos _up
    have h:=offsetBound pos
    cases reverse <;> simp [mark,texWindowTemplateBMotion,signedRulerAddress,Motion.delta,Int.ofNat_eq_natCast] <;> omega
  · intro i hi
    by_cases empty : N=0∨used=0
    · have iz : i=0 := by rcases empty with h|h <;> simp [h] at hi <;> omega
      subst i
      unfold start
      rw [ite_eq_left empty]
      cases reverse <;> simp [texWindowTemplateBAddress,mark,Int.ofNat_eq_natCast] <;> omega
    · have pos : 0<N := by by_contra no; exact empty (Or.inl (by omega))
      have h:=offsetBound pos
      unfold start
      rw [ite_eq_right empty]
      cases reverse <;> simp [mark,texWindowTemplateBAddress,texWindowTemplateBMotion,signedRulerAddress,Motion.delta,Int.ofNat_eq_natCast] <;> omega
  · intro i hi
    cases reverse <;> simp [mark,texWindowTemplateBMotion,signedRulerAddress,Motion.delta,Int.ofNat_eq_natCast] <;> omega
  · intro i hi
    unfold trailing
    cases reverse <;> simp [mark,texWindowTemplateBAddress,texWindowTemplateBMotion,signedRulerAddress,Motion.delta,Int.ofNat_eq_natCast] <;> omega

end TwoTapes.Physical.Preparation
