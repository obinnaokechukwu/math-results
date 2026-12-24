module
public import TuranConvex.PSDFourier
public import TuranConvex.GaussianPositivity
public import TuranConvex.BodyAutocorrelation
public import TuranConvex.PositiveDefinite
import all TuranConvex.Interface
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Module.Equiv.Pi

public import TuranConvex.ConcreteStar
public import TuranConvex.ExplicitLower
public import Mathlib.Algebra.Order.Archimedean.Basic

public section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace Pointwise ComplexOrder
namespace TuranConvex

/-- The genuine first-block, second-block Euclidean join. -/
noncomputable def turanProductJoin (m n : ℕ) :
    (Ambient m × Ambient n) ≃L[ℝ] Ambient (m + n) :=
  let A := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).prodCongr
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ))
  let B := (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin m) (Fin n)
    (fun _ => ℝ)).symm
  let C := ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (m + n) => ℝ) finSumFinEquiv
  let D := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + n) => ℝ)).symm
  A.trans (B.trans (C.trans D))

theorem turanProductJoin_measurePreserving (m n : ℕ) :
    MeasurePreserving (turanProductJoin m n)
      ((volume : Measure (Ambient m)).prod (volume : Measure (Ambient n))) volume := by
  let Em := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)
  let En := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let A := Em.prodCongr En
  let B := (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin m) (Fin n) (fun _ => ℝ)).symm
  let C := ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (m + n) => ℝ) finSumFinEquiv
  let D := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + n) => ℝ)).symm
  have hms : MeasurePreserving Em.symm volume volume := PiLp.volume_preserving_toLp (Fin m)
  have hns : MeasurePreserving En.symm volume volume := PiLp.volume_preserving_toLp (Fin n)
  have hm : MeasurePreserving Em volume volume :=
    MeasurePreserving.symm Em.symm.toHomeomorph.toMeasurableEquiv hms
  have hn : MeasurePreserving En volume volume :=
    MeasurePreserving.symm En.symm.toHomeomorph.toMeasurableEquiv hns
  have hA : MeasurePreserving A
      ((volume : Measure (Ambient m)).prod (volume : Measure (Ambient n))) volume := hm.prod hn
  have hB : MeasurePreserving B volume volume :=
    volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin n => ℝ)
  have hC : MeasurePreserving C volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin (m + n) => ℝ) finSumFinEquiv
  have hD : MeasurePreserving D volume volume := PiLp.volume_preserving_toLp (Fin (m + n))
  exact hD.comp (hC.comp (hB.comp hA))

/-- The actual marginal has the original angular spectrum on a dual slice. -/
theorem turanProduct_marginal_spectrum {m n : ℕ}
    (E : (Ambient m × Ambient n) ≃L[ℝ] Ambient (m + n))
    (hE : MeasurePreserving E
      ((volume : Measure (Ambient m)).prod (volume : Measure (Ambient n))) volume)
    {U : Set (Ambient m)} {V : Set (Ambient n)}
    (hU : IsCompact U) (hV : IsCompact V)
    {f : Ambient (m + n) → ℂ} (hf : Admissible (E '' (U ×ˢ V)) f) :
    let g : Ambient n → ℂ := fun y => ∫ x : Ambient m, f (E (x, y))
    let B : Ambient (m + n) →L[ℝ] Ambient n :=
      (ContinuousLinearMap.snd ℝ (Ambient m) (Ambient n)).comp E.symm.toContinuousLinearMap
    Continuous g ∧ tsupport g ⊆ V ∧ PositiveDefinite g ∧
      (∀ η, angularFourier g η = angularFourier f (B.adjoint η)) ∧
      (∫ y, g y) = ∫ z, f z := by
  let F : Ambient m × Ambient n → ℂ := f ∘ E
  let g : Ambient n → ℂ := fun y => ∫ x : Ambient m, F (x, y)
  let B : Ambient (m + n) →L[ℝ] Ambient n :=
    (ContinuousLinearMap.snd ℝ (Ambient m) (Ambient n)).comp E.symm.toContinuousLinearMap
  let μ : Measure (Ambient m) := volume
  let ν : Measure (Ambient n) := volume
  have hfC := hf.1
  have hfK : HasCompactSupport f :=
    ((hU.prod hV).image E.continuous).of_isClosed_subset isClosed_closure hf.2.2.2
  have hF : Continuous F := hfC.comp E.continuous
  have hfzero (x) (hx : x ∉ E '' (U ×ˢ V)) : f x = 0 := by
    by_contra hne
    exact hx (hf.2.2.2 (subset_tsupport _ hne))
  have hFzero (z : Ambient m × Ambient n) (hz : z ∉ U ×ˢ V) : F z = 0 := by
    apply hfzero
    rintro ⟨p, hp, he⟩
    exact hz (E.injective he ▸ hp)
  have hFI : Integrable F (μ.prod ν) :=
    hE.integrable_comp_of_integrable (hfC.integrable_of_hasCompactSupport hfK)
  have hgC : Continuous g := by
    apply continuous_of_dominated (bound := U.indicator (fun _ => (1 : ℝ)))
    · intro y
      exact (hF.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    · intro y
      filter_upwards with x
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx]
        change ‖f (E (x, y))‖ ≤ 1
        exact admissible_norm_le_one hf (E (x, y))
      · rw [Set.indicator_of_notMem hx, hFzero (x,y) (fun h => hx h.1), norm_zero]
    · apply (integrableOn_const hU.measure_lt_top.ne).integrable_indicator hU.measurableSet
    · exact Filter.Eventually.of_forall fun x => hF.comp (continuous_const.prodMk continuous_id)
  have hgV : tsupport g ⊆ V := by
    apply closure_minimal _ hV.isClosed
    intro y hy
    by_contra hny
    have hh : (fun x : Ambient m => F (x, y)) = 0 := by
      funext x
      exact hFzero (x,y) (fun h => hny h.2)
    exact hy (by change (∫ x, F (x,y)) = 0; rw [hh]; simp)
  have hgK : HasCompactSupport g := hV.of_isClosed_subset isClosed_closure hgV
  have hgSpec (η : Ambient n) : angularFourier g η = angularFourier f (B.adjoint η) := by
    let H : Ambient (m + n) → ℂ := fun z =>
      Complex.exp (-Complex.I * (inner ℝ z (B.adjoint η) : ℂ)) * f z
    have hnorm (z : Ambient (m + n)) : ‖H z‖ = ‖f z‖ := by
      have hh : ‖Complex.exp (-Complex.I * (inner ℝ z (B.adjoint η) : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        simp [Complex.mul_re]
      exact (norm_mul _ _).trans (by rw [hh, one_mul])
    have hHC : Continuous H := by dsimp [H]; fun_prop
    have hHI : Integrable H :=
      (hfC.integrable_of_hasCompactSupport hfK).norm.mono' hHC.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => le_of_eq (hnorm z))
    have hHE : Integrable (fun p => H (E p)) (μ.prod ν) :=
      hE.integrable_comp_of_integrable hHI
    let e := E.toHomeomorph.toMeasurableEquiv
    have hm : (∫ p, H (E p) ∂μ.prod ν) = ∫ z, H z :=
      hE.integral_comp e.measurableEmbedding H
    change (∫ y, Complex.exp (-Complex.I * (inner ℝ y η : ℂ)) * g y) = ∫ z, H z
    rw [← hm, integral_prod_symm _ hHE]
    apply integral_congr_ae
    filter_upwards with y
    rw [show g y = ∫ x, F (x,y) from rfl, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    have hp : inner ℝ (E (x,y)) (B.adjoint η) = inner ℝ y η := by
      rw [ContinuousLinearMap.adjoint_inner_right]
      simp [B]
    simp only [H, F, Function.comp_apply, hp]
  have hPD : PositiveDefinite g :=
    positiveDefinite_of_angularFourier_nonneg_L1 hgC
      (hgC.integrable_of_hasCompactSupport hgK) fun η => by
        rw [hgSpec]
        exact angularFourier_nonneg_of_positiveDefinite_compact hfC hfK hf.2.1 _
  refine ⟨hgC, hgV, hPD, hgSpec, ?_⟩
  let e := E.toHomeomorph.toMeasurableEquiv
  exact (integral_prod_symm F hFI).symm.trans (hE.integral_comp e.measurableEmbedding f)

/-- An actual normalized tensor; its objective is the complex product. -/
theorem turanProduct_tensor_admissible {m n : ℕ}
    (E : (Ambient m × Ambient n) ≃L[ℝ] Ambient (m + n))
    (hE : MeasurePreserving E
      ((volume : Measure (Ambient m)).prod (volume : Measure (Ambient n))) volume)
    {U : Set (Ambient m)} {V : Set (Ambient n)}
    (hU : IsCompact U) (hV : IsCompact V)
    {f : Ambient m → ℂ} {g : Ambient n → ℂ} (hf : Admissible U f) (hg : Admissible V g) :
    let F : Ambient (m + n) → ℂ := fun z => f (E.symm z).1 * g (E.symm z).2
    Admissible (E '' (U ×ˢ V)) F ∧
      (∫ z, F z) = (∫ x, f x) * (∫ y, g y) := by
  let F : Ambient (m + n) → ℂ := fun z => f (E.symm z).1 * g (E.symm z).2
  let μ : Measure (Ambient m) := volume
  let ν : Measure (Ambient n) := volume
  let X := E.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Ambient m) (Ambient n))
  let Y := E.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Ambient m) (Ambient n))
  let S : Set (Ambient (m + n)) := E '' (U ×ˢ V)
  have hS : IsCompact S := (hU.prod hV).image E.continuous
  have hF : Continuous F :=
    (hf.1.comp (continuous_fst.comp E.symm.continuous)).mul
      (hg.1.comp (continuous_snd.comp E.symm.continuous))
  have hfzero (x : Ambient m) (hx : x ∉ U) : f x = 0 := by
    by_contra hne
    exact hx (hf.2.2.2 (subset_tsupport _ hne))
  have hgzero (y : Ambient n) (hy : y ∉ V) : g y = 0 := by
    by_contra hne
    exact hy (hg.2.2.2 (subset_tsupport _ hne))
  have hFS : tsupport F ⊆ S := by
    apply closure_minimal _ hS.isClosed
    intro z hz
    by_contra hn
    have hout : E.symm z ∉ U ×ˢ V := fun h => hn ⟨E.symm z, h, E.apply_symm_apply z⟩
    by_cases hx : (E.symm z).1 ∈ U
    · have hy : (E.symm z).2 ∉ V := fun h => hout ⟨hx,h⟩
      exact hz (by simp [F,hgzero _ hy])
    · exact hz (by simp [F,hfzero _ hx])
  have hFK : HasCompactSupport F := hS.of_isClosed_subset isClosed_closure hFS
  have hfK : HasCompactSupport f := hU.of_isClosed_subset isClosed_closure hf.2.2.2
  have hgK : HasCompactSupport g := hV.of_isClosed_subset isClosed_closure hg.2.2.2
  let e := E.toHomeomorph.toMeasurableEquiv
  have hSpec (ζ : Ambient (m + n)) :
      angularFourier F ζ = angularFourier f (X.adjoint ζ) * angularFourier g (Y.adjoint ζ) := by
    let H : Ambient (m + n) → ℂ := fun z => Complex.exp (-Complex.I * (inner ℝ z ζ : ℂ)) * F z
    have hTransport := (hE.integral_comp e.measurableEmbedding H).symm
    change (∫ z, H z) = _
    rw [hTransport]
    calc
      (∫ z, H (E z) ∂μ.prod ν) =
          ∫ z, (Complex.exp (-Complex.I * (inner ℝ z.1 (X.adjoint ζ) : ℂ)) * f z.1) *
            (Complex.exp (-Complex.I * (inner ℝ z.2 (Y.adjoint ζ) : ℂ)) * g z.2) ∂μ.prod ν := by
        apply integral_congr_ae
        filter_upwards with z
        have hz : E z = X z.1 + Y z.2 := by
          change E z = E (z.1,0) + E (0,z.2)
          rw [← map_add]
          congr 1
          ext <;> simp
        have hp : inner ℝ (E z) ζ = inner ℝ z.1 (X.adjoint ζ) + inner ℝ z.2 (Y.adjoint ζ) := by
          rw [hz, inner_add_left, ContinuousLinearMap.adjoint_inner_right,
            ContinuousLinearMap.adjoint_inner_right]
        simp only [H, F, E.symm_apply_apply, hp, Complex.ofReal_add]
        rw [mul_add, Complex.exp_add]
        ring
      _ = _ := by
        unfold angularFourier
        exact integral_prod_mul (μ := μ) (ν := ν)
          (fun x : Ambient m => Complex.exp (-Complex.I * (inner ℝ x (X.adjoint ζ) : ℂ)) * f x)
          (fun y : Ambient n => Complex.exp (-Complex.I * (inner ℝ y (Y.adjoint ζ) : ℂ)) * g y)
  refine ⟨⟨hF, ?_, ?_, hFS⟩, ?_⟩
  · apply positiveDefinite_of_angularFourier_nonneg_L1 hF (hF.integrable_of_hasCompactSupport hFK)
    intro ζ
    rw [hSpec]
    exact mul_nonneg (angularFourier_nonneg_of_positiveDefinite_compact hf.1 hfK hf.2.1 _)
      (angularFourier_nonneg_of_positiveDefinite_compact hg.1 hgK hg.2.1 _)
  · simp [hf.2.2.1,hg.2.2.1]
  · rw [← hE.integral_comp e.measurableEmbedding F]
    simpa only [F, E.symm_apply_apply] using (integral_prod_mul f g)

private theorem productSlice_admissible {m n : ℕ}
    (E : (Ambient m × Ambient n) ≃L[ℝ] Ambient (m + n))
    {U : Set (Ambient m)} {V : Set (Ambient n)} (hU : IsClosed U)
    {f : Ambient (m + n) → ℂ} (hf : Admissible (E '' (U ×ˢ V)) f) :
    Admissible U (fun x => f (E (x,0))) := by
  refine ⟨hf.1.comp (E.continuous.comp (continuous_id.prodMk continuous_const)), ?_, ?_, ?_⟩
  · intro k x
    have hm := hf.2.1 k (fun i => E (x i, 0))
    refine (show Matrix.of (fun i j => f (E (x i,0) - E (x j,0))) =
      Matrix.of (fun i j => f (E (x i - x j,0))) by
        ext i j
        simp only [Matrix.of_apply, ← map_sub, Prod.mk_sub_mk, sub_zero]) ▸ hm
  · change f (E ((0,0) : Ambient m × Ambient n)) = 1
    rw [show ((0,0) : Ambient m × Ambient n) = 0 from rfl, map_zero]
    exact hf.2.2.1
  · apply closure_minimal _ hU
    intro x hx
    obtain ⟨z, hz, he⟩ := hf.2.2.2 (subset_tsupport _ hx)
    obtain rfl := E.injective he
    exact hz.1

private theorem productTestIntegral_nonneg {d : ℕ} {U : Set (Ambient d)}
    (hU : IsCompact U) {f : Ambient d → ℂ} (hf : Admissible U f) :
    (0 : ℂ) ≤ ∫ x, f x := by
  have hK : HasCompactSupport f := hU.of_isClosed_subset isClosed_closure hf.2.2.2
  simpa [angularFourier] using angularFourier_nonneg_of_positiveDefinite_compact hf.1 hK hf.2.1 0

private theorem productPD_zero_origin {d : ℕ} {g : Ambient d → ℂ}
    (hg : PositiveDefinite g) (hzero : g 0 = 0) : g = 0 := by
  funext x
  have hM := (hg 2 (![x,0] : Fin 2 → Ambient d)).det_nonneg
  rw [Matrix.det_fin_two] at hM
  simp [Matrix.of_apply, hzero, positiveDefinite_neg hg x, Complex.mul_conj'] at hM
  have hr : ‖g x‖ ^ 2 ≤ 0 := by exact_mod_cast hM
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (g x)])

private theorem productPD_normalize {d : ℕ} {V : Set (Ambient d)} (hV : IsCompact V)
    {g : Ambient d → ℂ} (hgc : Continuous g) (hgV : tsupport g ⊆ V) (hgPD : PositiveDefinite g)
    {a : ℝ} (ha : 0 < a) (hg0 : g 0 = (a : ℂ)) :
    Admissible V (fun y => (a⁻¹ : ℝ) * g y) := by
  let F : Ambient d → ℂ := fun y => (a⁻¹ : ℝ) * g y
  have hF : Continuous F := continuous_const.mul hgc
  have hFV : tsupport F ⊆ V := by
    apply closure_minimal _ hV.isClosed
    intro y hy
    apply hgV
    apply subset_tsupport _
    intro he
    exact hy (by simp [F,he])
  have hgK : HasCompactSupport g := hV.of_isClosed_subset isClosed_closure hgV
  have hFK : HasCompactSupport F := hV.of_isClosed_subset isClosed_closure hFV
  refine ⟨hF, ?_, ?_, hFV⟩
  · apply positiveDefinite_of_angularFourier_nonneg_L1 hF (hF.integrable_of_hasCompactSupport hFK)
    intro ξ
    have hspec : angularFourier F ξ = (a⁻¹ : ℝ) * angularFourier g ξ := by
      unfold angularFourier
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      dsimp [F]
      ring
    rw [hspec]
    exact mul_nonneg (Complex.nonneg_iff.mpr ⟨(inv_pos.mpr ha).le,rfl⟩)
      (angularFourier_nonneg_of_positiveDefinite_compact hgc hgK hgPD ξ)
  · change ((a⁻¹ : ℝ) : ℂ) * g 0 = 1
    rw [hg0, ← Complex.ofReal_mul, inv_mul_cancel₀ ha.ne', Complex.ofReal_one]

/-- Product equality for the actual supremum, with no duality or attainment. -/
theorem turanConstant_linear_product {m n : ℕ}
    (E : (Ambient m × Ambient n) ≃L[ℝ] Ambient (m + n))
    (hE : MeasurePreserving E
      ((volume : Measure (Ambient m)).prod (volume : Measure (Ambient n))) volume)
    {U : Set (Ambient m)} {V : Set (Ambient n)}
    (hU : IsCompact U) (hV : IsCompact V)
    (hU₀ : (ObjectiveValues U).Nonempty) (hV₀ : (ObjectiveValues V).Nonempty) :
    turanConstant (E '' (U ×ˢ V)) = turanConstant U * turanConstant V := by
  let S := E '' (U ×ˢ V)
  let TU := turanConstant U
  let TV := turanConstant V
  let TS := turanConstant S
  have hS : IsCompact S := (hU.prod hV).image E.continuous
  have hbU := objectiveValues_bddAbove_isCompact hU
  have hbV := objectiveValues_bddAbove_isCompact hV
  have hbS := objectiveValues_bddAbove_isCompact hS
  have hProd (a : ℝ) (ha : a ∈ ObjectiveValues U) (b : ℝ) (hb : b ∈ ObjectiveValues V) :
      a * b ∈ ObjectiveValues S := by
    obtain ⟨f,hf,heqf⟩ := ha
    obtain ⟨g,hg,heqg⟩ := hb
    obtain ⟨hFG,hint⟩ := turanProduct_tensor_admissible E hE hU hV hf hg
    refine ⟨_,hFG,?_⟩
    rw [hint, heqf, heqg, Complex.mul_re,
      ← (Complex.nonneg_iff.mp (productTestIntegral_nonneg hU hf)).2, zero_mul, sub_zero]
  have hS₀ : (ObjectiveValues S).Nonempty := by
    obtain ⟨a,ha⟩ := hU₀
    obtain ⟨b,hb⟩ := hV₀
    exact ⟨a*b,hProd a ha b hb⟩
  have hNonneg {d : ℕ} {Q : Set (Ambient d)} (hQ : IsCompact Q)
      (x : ℝ) (hx : x ∈ ObjectiveValues Q) : 0 ≤ x := by
    obtain ⟨f,hf,heq⟩ := hx
    rw [heq]
    exact (Complex.nonneg_iff.mp (productTestIntegral_nonneg hQ hf)).1
  have hTU : 0 ≤ TU := by
    obtain ⟨a,ha⟩ := hU₀
    exact (hNonneg hU a ha).trans (le_csSup hbU ha)
  have hTV : 0 ≤ TV := by
    obtain ⟨a,ha⟩ := hV₀
    exact (hNonneg hV a ha).trans (le_csSup hbV ha)
  have hTS : 0 ≤ TS := by
    obtain ⟨a,ha⟩ := hS₀
    exact (hNonneg hS a ha).trans (le_csSup hbS ha)
  have hLowerFixed (b : ℝ) (hb : b ∈ ObjectiveValues V) : TU * b ≤ TS := by
    rcases (hNonneg hV b hb).eq_or_lt with h | h
    · simp only [← h, mul_zero]
      exact hTS
    · apply (le_div_iff₀ h).mp
      apply csSup_le hU₀
      intro a ha
      exact (le_div_iff₀ h).mpr (le_csSup hbS (hProd a ha b hb))
  have hLower : TU * TV ≤ TS := by
    rcases hTU.eq_or_lt with h | h
    · simp only [← h, zero_mul]
      exact hTS
    · rw [mul_comm]
      apply (le_div_iff₀ h).mp
      apply csSup_le hV₀
      intro b hb
      exact (le_div_iff₀ h).mpr (by rw [mul_comm]; exact hLowerFixed b hb)
  refine le_antisymm ?_ hLower
  apply csSup_le hS₀
  rintro t ⟨f,hf,rfl⟩
  let g : Ambient n → ℂ := fun y => ∫ x : Ambient m, f (E (x,y))
  obtain ⟨hgC,hgV,hgPD,_hgSpec,hIg⟩ := turanProduct_marginal_spectrum E hE hU hV hf
  change (∫ y, g y) = ∫ z, f z at hIg
  have hs := productSlice_admissible E hU.isClosed hf
  have hzero : (0 : ℂ) ≤ g 0 := productTestIntegral_nonneg hU hs
  let a := (g 0).re
  have ha : 0 ≤ a := (Complex.nonneg_iff.mp hzero).1
  have heq : g 0 = (a : ℂ) := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp hzero).2.symm
  have haT : a ≤ TU := le_csSup hbU ⟨_,hs,rfl⟩
  rcases ha.eq_or_lt with h | h
  · have hzero' : g 0 = 0 := by rw [heq, ← h, Complex.ofReal_zero]
    have hg := productPD_zero_origin hgPD hzero'
    rw [← hIg, hg]
    simpa using mul_nonneg hTU hTV
  · have h_norm : Admissible V (fun y => ((a⁻¹ : ℝ) : ℂ) * g y) :=
      productPD_normalize hV hgC hgV hgPD h heq
    have hb_le : (a⁻¹ : ℝ) * (∫ y, g y).re ≤ TV := by
      apply le_csSup hbV
      refine ⟨_,h_norm,?_⟩
      rw [integral_const_mul]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hv : (∫ y, g y).re ≤ TV * a := by
      apply (div_le_iff₀ h).mp
      rw [div_eq_mul_inv, mul_comm (∫ y, g y).re]
      exact hb_le
    rw [← hIg]
    exact hv.trans (by rw [mul_comm TV a]; exact mul_le_mul_of_nonneg_right haT hTV)


/-- Actual product of origin-symmetric convex bodies in the named Euclidean
join, with genuine compactness and nonempty interior. -/
noncomputable def turanBodyProduct {m n : ℕ} (K : SymmetricBody m) (L : SymmetricBody n) :
    SymmetricBody (m + n) := by
  let E := turanProductJoin m n
  let U : Set (Ambient m) := K.1
  let V : Set (Ambient n) := L.1
  let S := E '' (U ×ˢ V)
  have hSconv : Convex ℝ S := (K.1.convex.prod L.1.convex).linear_image E.toLinearEquiv.toLinearMap
  have hScomp : IsCompact S := (K.1.isCompact.prod L.1.isCompact).image E.continuous
  have hSne : S.Nonempty := (K.1.nonempty.prod L.1.nonempty).image E
  refine ⟨⟨S,hSconv,hScomp,hSne⟩, ?_, ?_⟩
  · rintro z ⟨p,hp,rfl⟩
    exact ⟨-p,⟨K.2.1 _ hp.1,L.2.1 _ hp.2⟩,map_neg E p⟩
  · let Q := E '' (interior U ×ˢ interior V)
    have hQ : IsOpen Q := E.toHomeomorph.isOpenMap _ (isOpen_interior.prod isOpen_interior)
    have hQS : Q ⊆ S :=
      Set.image_mono (Set.prod_mono interior_subset interior_subset)
    have hin : Q ⊆ interior S := interior_maximal hQS hQ
    exact ((K.2.2.prod L.2.2).image E).mono hin

noncomputable def turanBodyRatio {d : ℕ} (K : SymmetricBody d) : ℝ :=
  turanConstant ((2 : ℝ) • (K.1 : Set (Ambient d))) /
    (volume (K.1 : Set (Ambient d))).toReal

/-- The Turán constant of the doubled product body is the product of the two constants. -/
theorem turanConstant_bodyProduct {m n : ℕ} (K : SymmetricBody m) (L : SymmetricBody n) :
    turanConstant ((2 : ℝ) • ((turanBodyProduct K L).1 : Set (Ambient (m + n)))) =
      turanConstant ((2 : ℝ) • (K.1 : Set (Ambient m))) *
        turanConstant ((2 : ℝ) • (L.1 : Set (Ambient n))) := by
  let E := turanProductJoin m n
  let U : Set (Ambient m) := K.1
  let V : Set (Ambient n) := L.1
  let S := E '' (U ×ˢ V)
  have hE := turanProductJoin_measurePreserving m n
  have hDouble : (2 : ℝ) • S = E '' (((2 : ℝ) • U) ×ˢ ((2 : ℝ) • V)) := by
    ext z
    constructor
    · rintro ⟨q,⟨⟨x,y⟩,hxy,rfl⟩,rfl⟩
      exact ⟨((2 : ℝ) • x, (2 : ℝ) • y), ⟨⟨x,hxy.1,rfl⟩,⟨y,hxy.2,rfl⟩⟩,
        map_smul E (2 : ℝ) (x,y)⟩
    · rintro ⟨⟨a,b⟩,⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩,rfl⟩
      exact ⟨E (x,y),⟨(x,y),⟨hx,hy⟩,rfl⟩,(map_smul E (2 : ℝ) (x,y)).symm⟩
  obtain ⟨ha,hi⟩ := normalized_bodyAutocorrelation_admissible K
  obtain ⟨hb,hj⟩ := normalized_bodyAutocorrelation_admissible L
  have hU₀ : (ObjectiveValues ((2 : ℝ) • U)).Nonempty := ⟨_,_,ha,hi.symm⟩
  have hV₀ : (ObjectiveValues ((2 : ℝ) • V)).Nonempty := ⟨_,_,hb,hj.symm⟩
  have hT := turanConstant_linear_product E hE (K.1.isCompact.smul (2 : ℝ))
    (L.1.isCompact.smul (2 : ℝ)) hU₀ hV₀
  change turanConstant ((2 : ℝ) • S) =
    turanConstant ((2 : ℝ) • U) * turanConstant ((2 : ℝ) • V)
  rw [hDouble, hT]

/-- The actual product body has the product of the two genuine ratios. -/
theorem turanBodyProduct_ratio {m n : ℕ} (K : SymmetricBody m) (L : SymmetricBody n) :
    turanBodyRatio (turanBodyProduct K L) = turanBodyRatio K * turanBodyRatio L := by
  let E := turanProductJoin m n
  let U : Set (Ambient m) := K.1
  let V : Set (Ambient n) := L.1
  let S := E '' (U ×ˢ V)
  have hE := turanProductJoin_measurePreserving m n
  have hS : IsCompact S := (K.1.isCompact.prod L.1.isCompact).image E.continuous
  have hVol : (volume S).toReal = (volume U).toReal * (volume V).toReal := by
    have h := hE.measure_preimage hS.measurableSet.nullMeasurableSet
    change ((volume : Measure (Ambient m)).prod (volume : Measure (Ambient n)))
      (E ⁻¹' (E '' (U ×ˢ V))) = volume S at h
    rw [Set.preimage_image_eq _ E.injective, Measure.prod_prod] at h
    rw [← h, ENNReal.toReal_mul]
  have hDouble : (2 : ℝ) • S = E '' (((2 : ℝ) • U) ×ˢ ((2 : ℝ) • V)) := by
    ext z
    constructor
    · rintro ⟨q,⟨⟨x,y⟩,hxy,rfl⟩,rfl⟩
      exact ⟨((2 : ℝ) • x, (2 : ℝ) • y), ⟨⟨x,hxy.1,rfl⟩,⟨y,hxy.2,rfl⟩⟩,
        map_smul E (2 : ℝ) (x,y)⟩
    · rintro ⟨⟨a,b⟩,⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩,rfl⟩
      exact ⟨E (x,y),⟨(x,y),⟨hx,hy⟩,rfl⟩,(map_smul E (2 : ℝ) (x,y)).symm⟩
  obtain ⟨ha,hi⟩ := normalized_bodyAutocorrelation_admissible K
  obtain ⟨hb,hj⟩ := normalized_bodyAutocorrelation_admissible L
  have hU₀ : (ObjectiveValues ((2 : ℝ) • U)).Nonempty := ⟨_,_,ha,hi.symm⟩
  have hV₀ : (ObjectiveValues ((2 : ℝ) • V)).Nonempty := ⟨_,_,hb,hj.symm⟩
  have hT := turanConstant_linear_product E hE (K.1.isCompact.smul (2 : ℝ))
    (L.1.isCompact.smul (2 : ℝ)) hU₀ hV₀
  change turanConstant ((2 : ℝ) • S) / (volume S).toReal =
    (turanConstant ((2 : ℝ) • U) / (volume U).toReal) *
    (turanConstant ((2 : ℝ) • V) / (volume V).toReal)
  rw [hDouble,hT,hVol,div_mul_div_comm]

/-- Arity of a positive power; r=0 denotes one copy. -/
def turanPositivePowerDim (d : ℕ) : ℕ → ℕ
  | 0 => d
  | r + 1 => turanPositivePowerDim d r + d

noncomputable def turanPositiveBodyPower {d : ℕ} (K : SymmetricBody d) :
    (r : ℕ) → SymmetricBody (turanPositivePowerDim d r)
  | 0 => K
  | r + 1 => turanBodyProduct (turanPositiveBodyPower K r) K

theorem turanPositiveBodyPower_ratio {d : ℕ} (K : SymmetricBody d) (r : ℕ) :
    turanBodyRatio (turanPositiveBodyPower K r) = (turanBodyRatio K) ^ (r + 1) := by
  induction r with
  | zero =>
    change turanBodyRatio K = turanBodyRatio K ^ 1
    rw [pow_one]
  | succ r ih =>
    change @turanBodyRatio (turanPositivePowerDim d r + d)
      (turanBodyProduct (turanPositiveBodyPower K r) K) = turanBodyRatio K ^ ((r + 1) + 1)
    rw [turanBodyProduct_ratio, ih]
    exact (pow_succ (turanBodyRatio K) (r + 1)).symm

theorem planarStar_powers_ratio_lower (K : SymmetricBody 2)
    (hK : (K.1 : Set (Ambient 2)) = planarStarBody) (r : ℕ) :
    (1 + 5 / 10^45 : ℝ) ^ (r + 1) < turanBodyRatio (turanPositiveBodyPower K r) := by
  rw [turanPositiveBodyPower_ratio]
  apply pow_lt_pow_left₀ _ (by norm_num) (Nat.succ_ne_zero _)
  simpa only [turanBodyRatio, hK] using planarStar_explicit_lower_ratio

/-- The manuscript's unrestricted-dimension ratio gain is genuinely unbounded;
every witness is a positive power of the literal planar body. -/
theorem planarStar_product_ratios_unbounded (M : ℝ) :
    ∃ (K : SymmetricBody 2) (r : ℕ),
      (K.1 : Set (Ambient 2)) = planarStarBody ∧
      M < turanBodyRatio (turanPositiveBodyPower K r) := by
  obtain ⟨K,hK⟩ := planarStarBody_symmetricBody
  let ε : ℝ := 5 / 10^45
  have hε : 0 < ε := by norm_num [ε]
  obtain ⟨r,hr⟩ := exists_nat_gt ((M - 1) / ε)
  have hlin : M < 1 + ((r + 1 : ℕ) : ℝ) * ε := by
    have hmul := (div_lt_iff₀ hε).mp hr
    push_cast
    nlinarith
  refine ⟨K,r,hK, hlin.trans_le ?_⟩
  have hBern : 1 + ((r + 1 : ℕ) : ℝ) * ε ≤ (1 + ε) ^ (r + 1) :=
    one_add_mul_le_pow (by linarith) (r + 1)
  exact hBern.trans (planarStar_powers_ratio_lower K hK r).le


/-- A fixed actual convex-body witness for the literal manuscript set. -/
noncomputable def turanPlanarStarWitness : SymmetricBody 2 :=
  Classical.choose planarStarBody_symmetricBody

theorem turanPlanarStarWitness_carrier :
    (turanPlanarStarWitness.1 : Set (Ambient 2)) = planarStarBody := by
  exact Classical.choose_spec planarStarBody_symmetricBody

/-- The canonical feasible value really belongs to the doubled-body
objective set; this does not assume any semantic positivity of the supremum. -/
theorem turanDouble_volume_mem_objectiveValues {d : ℕ} (K : SymmetricBody d) :
    (volume (K.1 : Set (Ambient d))).toReal ∈
      ObjectiveValues ((2 : ℝ) • (K.1 : Set (Ambient d))) := by
  obtain ⟨hAdm,hObj⟩ := normalized_bodyAutocorrelation_admissible K
  exact ⟨_,hAdm,hObj.symm⟩

theorem turanPositivePowerDim_eq (d r : ℕ) :
    turanPositivePowerDim d r = d * (r + 1) := by
  induction r with
  | zero => simp [turanPositivePowerDim]
  | succ r ih =>
    calc
      turanPositivePowerDim d (r + 1) = d * (r + 1) + d := by
        rw [turanPositivePowerDim, ih]
      _ = d * ((r + 1) + 1) := (Nat.mul_succ d (r + 1)).symm

/-- Both size and gain can be required simultaneously, witnessed by genuine
positive powers of a fixed literal planar body. -/
theorem planarStar_actual_power_dimension_and_ratio (N : ℕ) (M : ℝ) :
    ∃ r : ℕ, N < turanPositivePowerDim 2 r ∧
      M < turanBodyRatio (turanPositiveBodyPower turanPlanarStarWitness r) := by
  let ε : ℝ := 5 / 10^45
  have hε : 0 < ε := by norm_num [ε]
  obtain ⟨r,hr⟩ := exists_nat_gt (max ((M - 1) / ε) (N : ℝ))
  have hd : N < r := by
    exact_mod_cast (lt_of_le_of_lt (le_max_right ((M - 1) / ε) (N : ℝ)) hr)
  have hR : (M - 1) / ε < (r : ℝ) :=
    lt_of_le_of_lt (le_max_left ((M - 1) / ε) (N : ℝ)) hr
  have hlin : M < 1 + ((r + 1 : ℕ) : ℝ) * ε := by
    have hmul := (div_lt_iff₀ hε).mp hR
    push_cast
    nlinarith
  refine ⟨r, ?_, ?_⟩
  · rw [turanPositivePowerDim_eq]
    omega
  · have hBern : 1 + ((r + 1 : ℕ) : ℝ) * ε ≤ (1 + ε) ^ (r + 1) :=
      one_add_mul_le_pow (by linarith) _
    exact hlin.trans (hBern.trans_lt
      (planarStar_powers_ratio_lower turanPlanarStarWitness turanPlanarStarWitness_carrier r))

end TuranConvex
