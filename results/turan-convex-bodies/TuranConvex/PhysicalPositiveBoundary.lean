module

public import TuranConvex.RegularLevelNormal
public import TuranConvex.ScalarImplicitGraph
import all TuranConvex.RegularLevelNormal
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Smooth positive curvature of the actual physical boundary -/

public section

open Filter
open scoped ContDiff RealInnerProductSpace Topology

namespace TuranConvex

/-- A real smooth graph of the actual frontier at each point. A single
smooth defining function defines the physical body and frontier throughout
the graph cylinder. Its own unit Gauss field is outward and supports the
body at every point of the graph. The differentiated actual field has
strictly positive quadratic form on nonzero tangent vectors at the center. -/
def HasPhysicalPositiveCurvatureBoundary {d : ℕ} (K : SymmetricBody d) : Prop :=
  ∀ p ∈ frontier (K.1 : Set (Ambient d)),
    ∃ (Φ : Ambient d → ℝ)
      (A : (levelTangent Φ p × ℝ) ≃L[ℝ] Ambient d)
      (B : Set (levelTangent Φ p)) (a b : ℝ) (β : levelTangent Φ p → ℝ),
      let Γ := fun q : levelTangent Φ p ↦ p + A (q,β q)
      let N := levelOutwardUnitNormal Φ
      ContDiff ℝ ∞ Φ ∧ (∀ q t, A (q,t) = (q : Ambient d) + t • N p) ∧
      IsOpen B ∧ (0 : levelTangent Φ p) ∈ B ∧ (0 : ℝ) ∈ Set.Ioo a b ∧
      β 0 = 0 ∧ (∀ q ∈ B, β q ∈ Set.Ioo a b) ∧ ContDiffOn ℝ ∞ β B ∧
      (∀ q ∈ B, ∀ t ∈ Set.Ioo a b,
        let x := p + A (q,t)
        ((x ∈ (K.1 : Set (Ambient d)) ↔ Φ x ≤ Φ p) ∧
          (x ∈ frontier (K.1 : Set (Ambient d)) ↔ Φ x = Φ p))) ∧
      (∀ q ∈ B, ∀ t ∈ Set.Ioo a b,
        ((p + A (q,t) ∈ (K.1 : Set (Ambient d)) ↔ t ≤ β q) ∧
          (p + A (q,t) ∈ frontier (K.1 : Set (Ambient d)) ↔ t = β q))) ∧
      (∀ q ∈ B,
        let x := Γ q
        Φ x = Φ p ∧ levelRieszGradient Φ x ≠ 0 ∧ ‖N x‖ = 1 ∧
        ∀ y ∈ (K.1 : Set (Ambient d)), inner ℝ (N x) (y-x) ≤ 0) ∧
      HasFDerivAt Γ (levelTangent Φ p).subtypeL 0 ∧
      ∀ v : levelTangent Φ p, v ≠ 0 →
        0 < inner ℝ ((fderiv ℝ (N ∘ Γ) 0) v) (v : Ambient d)

/-- The existing oriented level witness agrees with the true body on its
whole smaller normal chart, including the unit outward Gauss normal away
from the center. -/
theorem hasPhysicalPositiveCurvatureBoundary_of_oriented_level {d : ℕ}
    (K : SymmetricBody d) (hK : HasSmoothPositiveCurvatureBoundary K) :
    HasPhysicalPositiveCurvatureBoundary K := by
  intro p hp
  obtain ⟨Φ,hΦ,hg,hKside,hFside,_,hpositive⟩ := hK p hp
  let T := levelTangent Φ p
  let N := levelOutwardUnitNormal Φ p
  let g := levelRieszGradient Φ p
  let D := fderiv ℝ Φ p
  have hD (w : Ambient d) : D w = inner ℝ g w :=
    InnerProductSpace.toDual_symm_apply.symm
  have hgpos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hDN : D N = ‖g‖ := by
    rw [hD]
    change inner ℝ g (‖g‖⁻¹ • g) = ‖g‖
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hgpos.ne', one_mul]
  have hDNpos : 0 < D N := hDN.symm ▸ hgpos
  have hker (q : T) : D (q : Ambient d) = 0 := q.2
  let nr : ℝ →L[ℝ] Ambient d := (ContinuousLinearMap.id ℝ ℝ).smulRight N
  let hco : Ambient d →L[ℝ] ℝ := (D N)⁻¹ • D
  let delta : Ambient d →L[ℝ] Ambient d :=
    ContinuousLinearMap.id ℝ (Ambient d) - nr.comp hco
  let A₁ : (T × ℝ) →L[ℝ] Ambient d :=
    T.subtypeL.comp (ContinuousLinearMap.fst ℝ T ℝ) +
      nr.comp (ContinuousLinearMap.snd ℝ T ℝ)
  have A₁_apply (z : T × ℝ) : A₁ z = (z.1 : Ambient d) + z.2 • N := rfl
  have hco_apply (x : Ambient d) : hco x = (D N)⁻¹ * D x := rfl
  have delta_apply (x : Ambient d) : delta x = x - hco x • N := rfl
  have delta_mem (x : Ambient d) : delta x ∈ T := by
    change D (delta x) = 0
    rw [delta_apply, map_sub, map_smul, hco_apply, smul_eq_mul]
    rw [mul_assoc, mul_comm (D x) (D N), ← mul_assoc, inv_mul_cancel₀ hDNpos.ne',
      one_mul, sub_self]
  let A₂ : Ambient d →L[ℝ] T × ℝ := (delta.codRestrict T delta_mem).prod hco
  have A₂_apply (x : Ambient d) : A₂ x = (⟨delta x, delta_mem x⟩, hco x) := rfl
  have h₁ : A₁.comp A₂ = ContinuousLinearMap.id ℝ (Ambient d) := by
    apply ContinuousLinearMap.ext
    intro x
    change A₁ (A₂ x) = x
    rw [A₁_apply, A₂_apply]
    change delta x + hco x • N = x
    rw [delta_apply, sub_add_cancel]
  have hco_A₁ (z : T × ℝ) : hco (A₁ z) = z.2 := by
    rw [hco_apply, A₁_apply, map_add, hker, zero_add, map_smul, smul_eq_mul, mul_comm z.2,
      ← mul_assoc, inv_mul_cancel₀ hDNpos.ne', one_mul]
  have h₂ : A₂.comp A₁ = ContinuousLinearMap.id ℝ (T × ℝ) := by
    apply ContinuousLinearMap.ext
    intro z
    change A₂ (A₁ z) = z
    refine Prod.ext (Subtype.ext ?_) (hco_A₁ z)
    change delta (A₁ z) = (z.1 : Ambient d)
    rw [delta_apply, hco_A₁, A₁_apply, add_sub_cancel_right]
  let A : (T × ℝ) ≃L[ℝ] Ambient d := ContinuousLinearEquiv.ofContinuousLinearMap A₁ A₂ h₁ h₂
  have hA (q : T) (t : ℝ) : A (q,t) = (q : Ambient d) + t • N := rfl
  let X : T × ℝ → Ambient d := fun z ↦ p + A z
  have X₀ : X (0,0) = p := by simp [X]
  have Xsmooth : ContDiff ℝ ∞ X :=
    contDiff_const.add A.toContinuousLinearMap.contDiff
  let S : Set (Ambient d) := {x |
    (x ∈ (K.1 : Set (Ambient d)) ↔ Φ x ≤ Φ p) ∧
    (x ∈ frontier (K.1 : Set (Ambient d)) ↔ Φ x = Φ p)}
  have hS : S ∈ 𝓝 p := hKside.and hFside
  obtain ⟨O,hOS,hO,hOp⟩ := mem_nhds_iff.mp hS
  let U := X ⁻¹' O
  have hU : IsOpen U := hO.preimage Xsmooth.continuous
  have hU₀ : ((0,0) : T × ℝ) ∈ U := by
    change X (0,0) ∈ O
    rwa [X₀]
  let G : T × ℝ → ℝ := Φ ∘ X
  have hG : ContDiff ℝ ∞ G := hΦ.comp Xsmooth
  have hG₀ : G (0,0) = Φ p := congrArg Φ X₀
  have hDX (z : T × ℝ) : HasFDerivAt X (A : (T × ℝ) →L[ℝ] Ambient d) z :=
    A.toContinuousLinearMap.hasFDerivAt.const_add p
  have hDG : fderiv ℝ G (0,0) = D.comp A.toContinuousLinearMap := by
    have hd : HasFDerivAt Φ D (X (0,0)) := by
      rw [X₀]
      exact (hΦ.differentiable (by simp) p).hasFDerivAt
    exact (hd.comp (0,0) (hDX (0,0))).fderiv
  have hGv : (fderiv ℝ G (0,0)) (0,1) = D N := by
    rw [hDG]
    change D (A (0,1)) = D N
    rw [hA]
    simp
  let _ : CompleteSpace T := ContinuousLinearMap.completeSpace_ker D
  have hGvpos : 0 < (fderiv ℝ G (0,0)) (0,1) := by
    rw [hGv]
    exact hDNpos
  obtain ⟨B,a,b,β,hB,hB₀,hI₀,hBU,hβ₀,hβI,hβ,hgraph,hsgn,hβderiv⟩ :=
    exists_scalar_implicit_graph (by simp : (∞ : WithTop ℕ∞) ≠ 0) G U hU
      0 0 hU₀ hG.contDiffOn hGvpos.ne'
  let I := Set.Ioo a b
  have hGmono (q : T) (hq : q ∈ B) : StrictMonoOn (fun t : ℝ ↦ G (q,t)) I := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo a b)
      (hG.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    intro t ht
    have htI : t ∈ I := interior_subset ht
    have hsign : 0 < (fderiv ℝ G (0,0)) (0,1) * (fderiv ℝ G (q,t)) (0,1) :=
      hsgn (q,t) ⟨hq,htI⟩
    have hp' : 0 < (fderiv ℝ G (q,t)) (0,1) :=
      pos_of_mul_pos_right hsign hGvpos.le
    have htder : HasDerivAt (fun t' : ℝ ↦ (q,t')) (0,1) t := by
      convert (hasDerivAt_const t q).prodMk (hasDerivAt_id' t) using 1
    have hb := (hG.differentiable (by simp) (q,t)).hasFDerivAt.comp_hasDerivAt t htder
    change 0 < deriv (G ∘ (fun t' : ℝ ↦ (q,t'))) t
    rw [hb.deriv]
    exact hp'
  have hbside (q : T) (hq : q ∈ B) (t : ℝ) (ht : t ∈ I) :
      X (q,t) ∈ (K.1 : Set (Ambient d)) ↔ t ≤ β q := by
    have hmem : X (q,t) ∈ O := hBU (show (q,t) ∈ B ×ˢ I from ⟨hq,ht⟩)
    have heq : G (q,β q) = G (0,0) := (hgraph q hq (β q) (hβI q hq)).2 rfl
    calc
      _ ↔ Φ (X (q,t)) ≤ Φ p := (hOS hmem).1
      _ ↔ G (q,t) ≤ G (q,β q) := by rw [heq, hG₀]; rfl
      _ ↔ _ := (hGmono q hq).le_iff_le ht (hβI q hq)
  have hfside (q : T) (hq : q ∈ B) (t : ℝ) (ht : t ∈ I) :
      X (q,t) ∈ frontier (K.1 : Set (Ambient d)) ↔ t = β q := by
    have hmem : X (q,t) ∈ O := hBU (show (q,t) ∈ B ×ˢ I from ⟨hq,ht⟩)
    calc
      _ ↔ Φ (X (q,t)) = Φ p := (hOS hmem).2
      _ ↔ G (q,t) = G (0,0) := by rw [hG₀]; rfl
      _ ↔ _ := hgraph q hq t ht
  have hβD : HasFDerivAt β (0 : T →L[ℝ] ℝ) 0 := by
    have hhorizontal : (fderiv ℝ G (0,0)).comp (ContinuousLinearMap.inl ℝ T ℝ) = 0 := by
      apply ContinuousLinearMap.ext
      intro q
      rw [hDG]
      change D (A (q,0)) = 0
      rw [hA, zero_smul, add_zero]
      exact hker q
    have h := hβderiv 0 hB₀
    dsimp only at h
    simpa only [hβ₀, hhorizontal, smul_zero] using h
  let γ : T → Ambient d := fun q ↦ X (q,β q)
  have hγ₀ : γ 0 = p := by simp only [γ, hβ₀, X₀]
  have hγD : HasFDerivAt γ T.subtypeL 0 := by
    have hβpair := (hasFDerivAt_id (0 : T)).prodMk hβD
    have hh := (hDX (0, β 0)).comp (0 : T) hβpair
    have he :
        A.toContinuousLinearMap.comp ((ContinuousLinearMap.id ℝ T).prod (0 : T →L[ℝ] ℝ)) =
          T.subtypeL := by
      apply ContinuousLinearMap.ext
      intro q
      change A (q,0) = (q : Ambient d)
      rw [hA, zero_smul, add_zero]
    rw [he] at hh
    exact hh
  have hgauss : DifferentiableAt ℝ (levelOutwardUnitNormal Φ) p :=
    (levelSecondFundamentalForm_eq_hessian ((hΦ.of_le (by simp)).contDiffAt) hg).1
  have hgaussD : HasFDerivAt ((levelOutwardUnitNormal Φ) ∘ γ)
      ((fderiv ℝ (levelOutwardUnitNormal Φ) p).comp T.subtypeL) 0 := by
    have h := hgauss.hasFDerivAt
    rw [← hγ₀] at h
    simpa only [hγ₀] using h.comp (0 : T) hγD
  have hPhysical (q : T) (hq : q ∈ B) (t : ℝ) (ht : t ∈ I) :
      ((X (q,t) ∈ (K.1 : Set (Ambient d)) ↔ Φ (X (q,t)) ≤ Φ p) ∧
        (X (q,t) ∈ frontier (K.1 : Set (Ambient d)) ↔ Φ (X (q,t)) = Φ p)) :=
    hOS (hBU (show (q,t) ∈ B ×ˢ I from ⟨hq,ht⟩))
  have hall (q : T) (hq : q ∈ B) :
      let x := γ q
      Φ x = Φ p ∧ levelRieszGradient Φ x ≠ 0 ∧ ‖levelOutwardUnitNormal Φ x‖ = 1 ∧
      ∀ y ∈ (K.1 : Set (Ambient d)), inner ℝ (levelOutwardUnitNormal Φ x) (y-x) ≤ 0 := by
    let z := (q,β q)
    let x := γ q
    let gx := levelRieszGradient Φ x
    let Dx := fderiv ℝ Φ x
    let K₀ := (K.1 : Set (Ambient d))
    change Φ x = Φ p ∧ gx ≠ 0 ∧ ‖levelOutwardUnitNormal Φ x‖ = 1 ∧
      ∀ y ∈ K₀, inner ℝ (levelOutwardUnitNormal Φ x) (y-x) ≤ 0
    have hz : z ∈ B ×ˢ I := ⟨hq,hβI q hq⟩
    have hxO : x ∈ O := hBU hz
    have hlevel : Φ x = Φ p :=
      ((hgraph q hq (β q) (hβI q hq)).2 rfl).trans hG₀
    have hxK : x ∈ K₀ := (hOS hxO).1.mpr hlevel.le
    have hdΦ : HasFDerivAt Φ Dx x := (hΦ.differentiable (by simp) x).hasFDerivAt
    have hGz : fderiv ℝ G z = Dx.comp A.toContinuousLinearMap :=
      (hdΦ.comp z (hDX z)).fderiv
    have hDNx : 0 < Dx N := by
      have hpos := pos_of_mul_pos_right (hsgn z hz) hGvpos.le
      rw [hGz] at hpos
      change 0 < Dx (A (0,1)) at hpos
      simpa only [hA, Submodule.coe_zero, zero_add, one_smul] using hpos
    have hDx (w : Ambient d) : inner ℝ gx w = Dx w :=
      InnerProductSpace.toDual_symm_apply
    have hgx : gx ≠ 0 := by
      intro he
      rw [← hDx N, he, inner_zero_left] at hDNx
      exact (lt_irrefl 0) hDNx
    have hlength : 0 < ‖gx‖ := norm_pos_iff.mpr hgx
    refine ⟨hlevel,hgx,?_,?_⟩
    · change ‖‖gx‖⁻¹ • gx‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hlength.le),
        inv_mul_cancel₀ hlength.ne']
    · intro y hy
      have hLocal : IsLocalMaxOn Φ K₀ x := by
        change ∀ᶠ w in 𝓝[K₀] x, Φ w ≤ Φ x
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO),
          self_mem_nhdsWithin (a := x) (s := K₀)] with w hwO hwK
        rw [hlevel]
        exact (hOS hwO).1.mp hwK
      have htangent : y-x ∈ posTangentConeAt K₀ x :=
        sub_mem_posTangentConeAt_of_segment_subset (K.1.convex.segment_subset hxK hy)
      have hderiv := hLocal.hasFDerivWithinAt_nonpos hdΦ.hasFDerivWithinAt htangent
      change inner ℝ (‖gx‖⁻¹ • gx) (y-x) ≤ 0
      rw [real_inner_smul_left, hDx]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hlength.le) hderiv
  refine ⟨Φ,A,B,a,b,β,hΦ,hA,hB,hB₀,hI₀,hβ₀,hβI,hβ,hPhysical,
    (fun q hq t ht ↦ ⟨hbside q hq t ht,hfside q hq t ht⟩),hall,hγD,?_⟩
  intro v hv
  change 0 < inner ℝ ((fderiv ℝ ((levelOutwardUnitNormal Φ) ∘ γ) 0) v) (v : Ambient d)
  rw [hgaussD.fderiv]
  exact hpositive v hv

end TuranConvex
