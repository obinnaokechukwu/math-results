module

public import TuranConvex.SamplingParseval
public import TuranConvex.SamplingPolarization
public import TuranConvex.CompactInteriorNormalization
import TuranConvex.SamplingElementaryAtom
import all TuranConvex.SamplingParseval
import TuranConvex.OffTipCutoffs
import all TuranConvex.Interface
import TuranConvex.BodyAutocorrelation
import TuranConvex.PSDFourier
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

open MeasureTheory Filter
open scoped BigOperators ComplexOrder ENNReal Pointwise RealInnerProductSpace Topology

namespace TuranConvex

/-- Actual mass-one autocorrelation of the literal ε/2-ball. The strict
ε>0 guard belongs to the accompanying real properties. -/
noncomputable def samplingBallApproximateIdentity {d : ℕ} (ε : ℝ) : Ambient d → ℂ :=
  let B := Metric.closedBall (0 : Ambient d) (ε / 2)
  let v := (volume B).toReal
  fun x ↦ ((↑(v ^ (2 : ℕ)) : ℂ)⁻¹) * bodyAutocorrelation B x

private theorem sampling_angular_zero {d : ℕ} (f : Ambient d → ℂ) :
    angularFourier f 0 = ∫ x, f x := by
  simp [angularFourier]

private theorem sampling_angular_const_mul {d : ℕ} (c : ℂ) (f : Ambient d → ℂ) (ξ : Ambient d) :
    angularFourier (fun x ↦ c * f x) ξ = c * angularFourier f ξ := by
  unfold angularFourier
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

private theorem sampling_closedBall_body {d : ℕ} (r : ℝ) (hr : 0 < r) :
    ∃ K : SymmetricBody d, (K.1 : Set (Ambient d)) = Metric.closedBall 0 r := by
  let B := Metric.closedBall (0 : Ambient d) r
  have hB0 : (0 : Ambient d) ∈ B := Metric.mem_closedBall_self hr.le
  have hBn : ∀ x ∈ B, -x ∈ B := by
    intro x hx
    simpa [B, Metric.mem_closedBall, dist_zero_right] using hx
  have hBint : (interior B).Nonempty := by
    refine ⟨0,?_⟩
    exact interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (Metric.mem_ball_self hr)
  exact ⟨⟨⟨B,convex_closedBall 0 r,isCompact_closedBall 0 r,⟨0,hB0⟩⟩,hBn,hBint⟩,rfl⟩

private theorem sampling_ball_indicator_even {d : ℕ} (r : ℝ) :
    Function.Even (bodyIndicator (Metric.closedBall (0 : Ambient d) r)) := by
  intro x
  have hz : -x ∈ Metric.closedBall (0 : Ambient d) r ↔
      x ∈ Metric.closedBall (0 : Ambient d) r := by
    simp [Metric.mem_closedBall,dist_zero_right]
  by_cases hx : x ∈ Metric.closedBall (0 : Ambient d) r
  · simp [bodyIndicator,hx,hz.mpr hx]
  · simp [bodyIndicator,hx,mt hz.mp hx]

private theorem sampling_ball_auto_even {d : ℕ} (r : ℝ) :
    Function.Even (bodyAutocorrelation (Metric.closedBall (0 : Ambient d) r)) := by
  let B := Metric.closedBall (0 : Ambient d) r
  let g := bodyIndicator B
  have he : Function.Even g := sampling_ball_indicator_even r
  intro x
  change (∫ t : Ambient d, g t * star (g (-(-x-t)))) =
    ∫ t : Ambient d, g t * star (g (-(x-t)))
  rw [← integral_neg_eq_self (fun t : Ambient d ↦ g t * star (g (-(-x-t)))) volume]
  apply integral_congr_ae
  filter_upwards with t
  rw [he t, show -(-x - -t) = x - t by abel, he (x - t)]

private theorem sampling_ball_auto_value {d : ℕ} (r : ℝ) (x : Ambient d) :
    let B := Metric.closedBall (0 : Ambient d) r
    let E := B ∩ {t : Ambient d | -(x-t) ∈ B}
    bodyAutocorrelation B x = (((volume E).toReal : ℝ) : ℂ) := by
  let B := Metric.closedBall (0 : Ambient d) r
  let E := B ∩ {t : Ambient d | -(x-t) ∈ B}
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hE : MeasurableSet E := hB.inter (hB.preimage (by fun_prop))
  have heq : (fun t : Ambient d ↦ bodyIndicator B t * star (bodyIndicator B (-(x-t)))) =
      E.indicator (fun _ ↦ (1 : ℂ)) := by
    funext t
    unfold bodyIndicator
    by_cases ht : t ∈ B
    · by_cases hx : -(x - t) ∈ B
      · have he : t ∈ E := ⟨ht,hx⟩
        rw [Set.indicator_of_mem ht, Set.indicator_of_mem hx, Set.indicator_of_mem he]
        simp
      · have he : t ∉ E := fun h ↦ hx h.2
        rw [Set.indicator_of_mem ht, Set.indicator_of_notMem hx, Set.indicator_of_notMem he]
        simp
    · have he : t ∉ E := fun h ↦ ht h.1
      rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem he, zero_mul]
  change (∫ t : Ambient d, bodyIndicator B t * star (bodyIndicator B (-(x-t)))) =
    (((volume E).toReal : ℝ) : ℂ)
  rw [heq,integral_indicator_const _ hE]
  simp [Measure.real,Complex.real_smul]

/-- All properties of the actual approximate identity used by the proof. -/
theorem samplingBallApproximateIdentity_properties {d : ℕ} (ε : ℝ) (hε : 0 < ε) :
    let ρ := samplingBallApproximateIdentity (d := d) ε
    Continuous ρ ∧ HasCompactSupport ρ ∧ Function.Even ρ ∧
    tsupport ρ ⊆ Metric.closedBall (0 : Ambient d) ε ∧
    (∫ x, ρ x) = 1 ∧
    (∀ x, (ρ x).im = 0 ∧ 0 ≤ (ρ x).re) ∧
    ∀ ξ, (angularFourier ρ ξ).im = 0 ∧ 0 ≤ (angularFourier ρ ξ).re := by
  let B := Metric.closedBall (0 : Ambient d) (ε / 2)
  let v := (volume B).toReal
  let c : ℂ := (↑(v ^ (2 : ℕ)) : ℂ)⁻¹
  let A := bodyAutocorrelation B
  let ρ := samplingBallApproximateIdentity (d := d) ε
  have hρ : ρ = fun x ↦ c * A x := rfl
  obtain ⟨K,hK⟩ := sampling_closedBall_body (d := d) (ε/2) (half_pos hε)
  obtain ⟨hAcont,hAint,hAsupp⟩ := bodyAutocorrelation_regular K
  obtain ⟨hv,_,hAmass,hAFourier⟩ := bodyAutocorrelation_identities K
  have hB : (K.1 : Set (Ambient d)) = B := hK
  rw [hB] at hAcont hAint hAsupp hv hAmass hAFourier
  have hv' : 0 < v := hv
  have hvr : 0 < (v ^ (2 : ℕ))⁻¹ := inv_pos.mpr (pow_pos hv' _)
  have hc : c = (((v ^ (2 : ℕ))⁻¹ : ℝ) : ℂ) := by
    simp [c,Complex.ofReal_inv]
  have hCont : Continuous ρ := by
    rw [hρ]
    exact continuous_const.mul hAcont
  have hSupp : tsupport ρ ⊆ Metric.closedBall (0 : Ambient d) ε := by
    rw [hρ]
    refine tsupport_mul_subset_right.trans (hAsupp.trans ?_)
    rintro x ⟨y,hy,rfl⟩
    change y ∈ Metric.closedBall (0 : Ambient d) (ε/2) at hy
    rw [Metric.mem_closedBall,dist_zero_right] at hy ⊢
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hMass : (∫ x, ρ x) = 1 := by
    rw [hρ,integral_const_mul,hAmass]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hv'.ne'))
  refine ⟨hCont,(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hSupp,
    ?_,hSupp,hMass,?_,?_⟩
  · intro x
    change c * A (-x) = c * A x
    exact congrArg (fun y : ℂ ↦ c * y) (sampling_ball_auto_even (ε/2) x)
  · intro x
    have hAx := sampling_ball_auto_value (ε/2) x
    dsimp only at hAx
    change (ρ x).im = 0 ∧ 0 ≤ (ρ x).re
    rw [hρ,hc]
    change ((↑((v ^ (2 : ℕ))⁻¹) : ℂ) * bodyAutocorrelation B x).im = 0 ∧
      0 ≤ ((↑((v ^ (2 : ℕ))⁻¹) : ℂ) * bodyAutocorrelation B x).re
    rw [hAx,← Complex.ofReal_mul,Complex.ofReal_im,Complex.ofReal_re]
    exact ⟨rfl,mul_nonneg hvr.le ENNReal.toReal_nonneg⟩
  · intro ξ
    change (angularFourier ρ ξ).im = 0 ∧ 0 ≤ (angularFourier ρ ξ).re
    rw [hρ,sampling_angular_const_mul,hAFourier,hc,← Complex.ofReal_mul,
      Complex.ofReal_im,Complex.ofReal_re]
    exact ⟨rfl,mul_nonneg hvr.le (sq_nonneg _)⟩

private theorem sampling_neg_mem_interior {d : ℕ} (K : SymmetricBody d)
    {x : Ambient d} (hx : x ∈ interior (K.1 : Set (Ambient d))) :
    -x ∈ interior (K.1 : Set (Ambient d)) := by
  apply interior_maximal (t := (fun z : Ambient d ↦ -z) ⁻¹' interior (K.1 : Set (Ambient d)))
    (s := (K.1 : Set (Ambient d))) ?_ (isOpen_interior.preimage continuous_neg)
  · simpa using hx
  · intro y hy
    simpa using K.2.1 (-y) (interior_subset hy)

/-- A genuine finite cut of the actual compact-interior test, with
literal translating points and a single common radius for mollification. -/
theorem sampling_compactInterior_partition {d : ℕ} (K : SymmetricBody d)
    (f : Ambient d → ℂ) (hf : Continuous f)
    (hs : tsupport f ⊆ interior ((2 : ℝ) • (K.1 : Set (Ambient d)))) :
    ∃ (N : ℕ) (z : Fin N → Ambient d) (p : Fin N → Ambient d → ℂ) (r : ℝ),
      0 < r ∧
      (∀ i, z i ∈ interior (K.1 : Set (Ambient d)) ∧
        (∀ x ∈ Metric.closedBall (0 : Ambient d) r, x + z i ∈ interior (K.1 : Set (Ambient d))) ∧
        Continuous (p i) ∧ HasCompactSupport (p i) ∧
        tsupport (p i) ⊆ {x | x + z i ∈ interior (K.1 : Set (Ambient d))}) ∧
      ∀ x : Ambient d, (∑ i : Fin N, p i x) = f x := by
  classical
  let S := (K.1 : Set (Ambient d))
  let C := tsupport f
  let Z := interior S
  let U (z : Z) := {x : Ambient d | x + (z : Ambient d) ∈ interior S}
  have hOpen (z : Z) : IsOpen (U z) := isOpen_interior.preimage (continuous_id.add continuous_const)
  have hC : IsCompact C := (K.1.isCompact.smul (2 : ℝ)).of_isClosed_subset
    (isClosed_tsupport f) (hs.trans interior_subset)
  have hCover : C ⊆ ⋃ z : Z, U z := by
    intro t ht
    have ht' := hs ht
    change t ∈ interior ((2 : ℝ) • S) at ht'
    rw [interior_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] at ht'
    obtain ⟨u,hu,rfl⟩ := ht'
    let z : Z := ⟨-u,sampling_neg_mem_interior K hu⟩
    refine Set.mem_iUnion.mpr ⟨z,?_⟩
    change (2 : ℝ) • u + -u ∈ interior S
    simpa [two_smul] using hu
  obtain ⟨N,j,ψ,hψ,hSum⟩ := offTip_finite_compact_partition (n := 0) C hC U hOpen hCover
  let z (i : Fin N) : Ambient d := (j i : Ambient d)
  let p (i : Fin N) (x : Ambient d) : ℂ := (ψ i x : ℂ) * f x
  have hz (i : Fin N) : z i ∈ interior S := (j i).property
  have hAll : ∀ᶠ x : Ambient d in 𝓝 0, ∀ i : Fin N, x + z i ∈ interior S := by
    apply Filter.eventually_all.2
    intro i
    have hNz : (0 : Ambient d) ∈ U (j i) := by simp [U]
    exact (hOpen (j i)).mem_nhds hNz
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp hAll
  have hps (i : Fin N) : tsupport (p i) ⊆ tsupport (ψ i) := by
    apply closure_mono
    intro x hx
    apply Function.mem_support.mpr
    intro hz0
    exact (Function.mem_support.mp hx) (by simp [p,hz0])
  refine ⟨N,z,p,r/2,half_pos hr,?_,?_⟩
  · intro i
    refine ⟨hz i,?_,?_,(hψ i).2.1.of_isClosed_subset (isClosed_tsupport _) (hps i),
      (hps i).trans (hψ i).2.2⟩
    · intro x hx
      exact hrU (Metric.closedBall_subset_ball (half_lt_self hr) hx) i
    · exact (Complex.continuous_ofReal.comp (hψ i).1.continuous).mul hf
  · intro x
    by_cases hx : x ∈ C
    · change (∑ i : Fin N, (ψ i x : ℂ) * f x) = f x
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, hSum x hx]
      simp
    · have hz0 : f x = 0 := Function.notMem_support.mp (fun h ↦ hx (subset_tsupport f h))
      simp [p,hz0]

private theorem samplingL2On_of_continuous_zero_off {d : ℕ} (K : SymmetricBody d)
    (f : Ambient d → ℂ) (hf : Continuous f)
    (hz : ∀ x, x ∉ (K.1 : Set (Ambient d)) → f x = 0) :
    SamplingL2On K f := by
  have hc : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact K.1.isCompact
      (fun x hx ↦ by by_contra hn; exact (Function.mem_support.mp hx) (hz x hn))
  unfold SamplingL2On
  exact ⟨hf.memLp_of_hasCompactSupport hc,Filter.Eventually.of_forall hz⟩

private theorem sampling_phase_integrable {d : ℕ} {f : Ambient d → ℂ}
    (hf : Integrable f volume) (ξ : Ambient d) :
    Integrable (fun x ↦ Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x) := by
  apply hf.bdd_mul (c := 1)
  · apply Continuous.aestronglyMeasurable
    fun_prop
  · apply Filter.Eventually.of_forall
    intro x
    rw [show -Complex.I * (inner ℝ x ξ : ℂ) =
      ((-(inner ℝ x ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact (Complex.norm_exp_ofReal_mul_I _).le

private theorem sampling_angular_finset_sum {d N : ℕ} (f : Fin N → Ambient d → ℂ)
    (hf : ∀ i, Integrable (f i) volume) (ξ : Ambient d) :
    angularFourier (fun x ↦ ∑ i, f i x) ξ = ∑ i, angularFourier (f i) ξ := by
  simp only [angularFourier,Finset.mul_sum]
  exact integral_finsetSum Finset.univ (fun i _ ↦ sampling_phase_integrable (hf i) ξ)

private theorem sampling_conj_of_im_zero {z : ℂ} (h : z.im = 0) : star z = z := by
  apply Complex.ext <;> simp [h]

/-- Finite summation of the actual translated pairings, with the same
genuine ball autocorrelation in every pair. -/
theorem exactSampling_mollified_compactInterior_pairing {d : ℕ} (K : SymmetricBody d)
    (μ : Measure (Ambient d)) (hμ : ExactSampling K μ) (f : Ambient d → ℂ)
    (hf : Admissible (interior ((2 : ℝ) • (K.1 : Set (Ambient d)))) f) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ε < r →
      let ρ := samplingBallApproximateIdentity (d := d) ε
      Integrable (fun ξ ↦ angularFourier f ξ * angularFourier ρ ξ) μ ∧
      (∫ ξ, angularFourier f ξ * angularFourier ρ ξ ∂μ) =
        ∫ x, f x * ρ x := by
  classical
  let S := (K.1 : Set (Ambient d))
  obtain ⟨N,z,p,r,hr,hp,hSum⟩ := sampling_compactInterior_partition K f hf.1 hf.2.2.2
  refine ⟨r,hr,?_⟩
  intro ε hε hεr
  let ρ := samplingBallApproximateIdentity (d := d) ε
  obtain ⟨hρC,_,_,hρSupp,_,hρReal,hρAngular⟩ := samplingBallApproximateIdentity_properties (d := d) ε hε
  have hpOn (i : Fin N) : SamplingL2On K (fun x ↦ p i (x-z i)) := by
    apply samplingL2On_of_continuous_zero_off K
    · exact (hp i).2.2.1.comp (continuous_id.sub continuous_const)
    · intro x hx
      by_contra h
      have hmem := (hp i).2.2.2.2 (subset_tsupport (p i) (Function.mem_support.mpr h))
      change x-z i+z i ∈ interior S at hmem
      rw [sub_add_cancel] at hmem
      exact hx (interior_subset hmem)
  have hρOn (i : Fin N) : SamplingL2On K (fun x ↦ ρ (x-z i)) := by
    apply samplingL2On_of_continuous_zero_off K
    · exact hρC.comp (continuous_id.sub continuous_const)
    · intro x hx
      by_contra h
      have hmem := hρSupp (subset_tsupport ρ (Function.mem_support.mpr h))
      have hlarge := Metric.closedBall_subset_closedBall hεr.le hmem
      have hinside := (hp i).2.1 (x-z i) hlarge
      rw [sub_add_cancel] at hinside
      exact hx (interior_subset hinside)
  have hpair (i : Fin N) :=
    exactSampling_polarized_common_translation K μ hμ (p i) ρ (z i) (hpOn i) (hρOn i)
  have hρStar (x : Ambient d) : star (ρ x) = ρ x :=
    sampling_conj_of_im_zero (hρReal x).1
  have hFStar (ξ : Ambient d) : star (angularFourier ρ ξ) = angularFourier ρ ξ :=
    sampling_conj_of_im_zero (hρAngular ξ).1
  have hFp (i : Fin N) :
      Integrable (fun ξ ↦ angularFourier (p i) ξ * angularFourier ρ ξ) μ := by
    simpa only [hFStar] using (hpair i).1
  have hPp (i : Fin N) : Integrable (fun x ↦ p i x * ρ x) volume := by
    simpa only [hρStar] using (hpair i).2.1
  have hEq (i : Fin N) :
      (∫ ξ, angularFourier (p i) ξ * angularFourier ρ ξ ∂μ) = ∫ x, p i x * ρ x := by
    simpa only [hFStar,
      hρStar] using (hpair i).2.2
  have hpInt (i : Fin N) : Integrable (p i) volume :=
    (hp i).2.2.1.integrable_of_hasCompactSupport (hp i).2.2.2.1
  have hfSum : (fun x ↦ ∑ i, p i x) = f := funext hSum
  have hFreqEq : (fun ξ ↦ angularFourier f ξ * angularFourier ρ ξ) =
      fun ξ ↦ ∑ i, angularFourier (p i) ξ * angularFourier ρ ξ := by
    funext ξ
    rw [← Finset.sum_mul, ← sampling_angular_finset_sum p hpInt ξ, hfSum]
  have hPhysEq : (fun x ↦ f x * ρ x) = fun x ↦ ∑ i, p i x * ρ x := by
    funext x
    rw [← Finset.sum_mul,hSum]
  change Integrable (fun ξ ↦ angularFourier f ξ * angularFourier ρ ξ) μ ∧
    (∫ ξ, angularFourier f ξ * angularFourier ρ ξ ∂μ) = ∫ x, f x * ρ x
  rw [hFreqEq,hPhysEq]
  refine ⟨integrable_finsetSum Finset.univ (fun i _ ↦ hFp i),?_⟩
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hFp i),
    integral_finsetSum Finset.univ (fun i _ ↦ hPp i)]
  exact Finset.sum_congr rfl (fun i _ ↦ hEq i)

private theorem sampling_re_mollified_tendsto_one {d : ℕ} (f : Ambient d → ℂ)
    (hf : Continuous f) (hf0 : f 0 = 1) :
    Tendsto (fun ε : ℝ ↦ (∫ x, f x * samplingBallApproximateIdentity ε x).re)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hComplex : Tendsto (fun ε : ℝ ↦ ∫ x, f x * samplingBallApproximateIdentity ε x)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
    apply Metric.tendsto_nhds.2
    intro δ hδ
    obtain ⟨s,hs,hClose⟩ :=
      Metric.continuousAt_iff.mp (hf.continuousAt : ContinuousAt f (0 : Ambient d)) (δ/2) (half_pos hδ)
    have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < s := nhdsWithin_le_nhds (Iio_mem_nhds hs)
    filter_upwards [self_mem_nhdsWithin, hsmall] with ε hε hεs
    change 0 < ε at hε
    let ρ := samplingBallApproximateIdentity (d := d) ε
    obtain ⟨hρC,hρCp,_,hρSupp,hMass,hρPos,_⟩ := samplingBallApproximateIdentity_properties (d := d) ε hε
    have hM : (∫ x, ρ x) = 1 := hMass
    have hρInt : Integrable ρ volume := hρC.integrable_of_hasCompactSupport hρCp
    have hMul : Integrable (fun x ↦ f x * ρ x) volume :=
      (hf.mul hρC).integrable_of_hasCompactSupport hρCp.mul_left
    have hSub : Integrable (fun x ↦ (f x - 1) * ρ x) volume :=
      ((hf.sub continuous_const).mul hρC).integrable_of_hasCompactSupport hρCp.mul_left
    have hRealNorm (x : Ambient d) : ‖ρ x‖ = (ρ x).re := by
      have hx : ρ x = (((ρ x).re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa only [Complex.ofReal_im] using (hρPos x).1)
      calc
        ‖ρ x‖ = ‖(((ρ x).re : ℝ) : ℂ)‖ := congrArg norm hx
        _ = (ρ x).re := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hρPos x).2]
    have hPoint (x : Ambient d) : ‖(f x - 1) * ρ x‖ ≤ (δ/2) * (ρ x).re := by
      by_cases hx : x ∈ tsupport ρ
      · have hxS : dist x 0 < s := (Metric.mem_closedBall.mp (hρSupp hx)).trans_lt hεs
        have H := hClose hxS
        rw [dist_eq_norm,hf0] at H
        rw [norm_mul,hRealNorm]
        exact mul_le_mul_of_nonneg_right H.le (hρPos x).2
      · have hz : ρ x = 0 := Function.notMem_support.mp (fun hn ↦ hx (subset_tsupport ρ hn))
        simp [hz]
    have hDiff : (∫ x, f x * ρ x) - 1 = ∫ x, (f x - 1) * ρ x := by
      calc
        _ = (∫ x, f x * ρ x) - ∫ x, ρ x := congrArg (fun z : ℂ ↦ (∫ x, f x * ρ x) - z) hM.symm
        _ = _ := by
          rw [← integral_sub hMul hρInt]
          exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (sub_one_mul (f x) (ρ x)).symm)
    have hRealMass : (∫ x, (ρ x).re) = 1 :=
      (integral_re hρInt).trans (congrArg Complex.re hM)
    change dist (∫ x, f x * ρ x) 1 < δ
    rw [dist_eq_norm,hDiff]
    calc
      _ ≤ ∫ x, ‖(f x - 1) * ρ x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, (δ/2) * (ρ x).re :=
        integral_mono hSub.norm (hρInt.re.const_mul _) hPoint
      _ = δ/2 := by rw [integral_const_mul,hRealMass,mul_one]
      _ < δ := half_lt_self hδ
  simpa only [Function.comp_def, Complex.one_re] using (Complex.continuous_re.tendsto (1 : ℂ)).comp hComplex

private theorem sampling_origin_compactInterior_objective_le_one {d : ℕ}
    (K : SymmetricBody d) (μ : Measure (Ambient d)) (hμ : ExactSampling K μ) (f : Ambient d → ℂ)
    (hf : Admissible (interior ((2 : ℝ) • (K.1 : Set (Ambient d)))) f) :
    μ ({0} : Set (Ambient d)) * ENNReal.ofReal ((∫ x, f x).re) ≤ 1 := by
  have hc : HasCompactSupport f := (K.1.isCompact.smul (2 : ℝ)).of_isClosed_subset
    (isClosed_tsupport f) (hf.2.2.2.trans interior_subset)
  have hPos (ξ : Ambient d) := Complex.nonneg_iff.mp
    (angularFourier_nonneg_of_positiveDefinite_compact hf.1 hc hf.2.1 ξ)
  obtain ⟨r,hr,hPair⟩ := exactSampling_mollified_compactInterior_pairing K μ hμ f hf
  have hEventually : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      μ ({0} : Set (Ambient d)) * ENNReal.ofReal ((∫ x, f x).re) ≤
        ENNReal.ofReal ((∫ x, f x * samplingBallApproximateIdentity ε x).re) := by
    have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < r := nhdsWithin_le_nhds (Iio_mem_nhds hr)
    filter_upwards [self_mem_nhdsWithin,hsmall] with ε hε hεr
    change 0 < ε at hε
    let ρ := samplingBallApproximateIdentity (d := d) ε
    obtain ⟨_,_,_,_,hMass,_,hρPos⟩ := samplingBallApproximateIdentity_properties (d := d) ε hε
    have hFρzero : angularFourier ρ 0 = 1 := (sampling_angular_zero ρ).trans hMass
    obtain ⟨hInt,hEq⟩ := hPair ε hε hεr
    let H := fun ξ ↦ (angularFourier f ξ * angularFourier ρ ξ).re
    have hHInt : Integrable H μ := hInt.re
    have hHPos (ξ : Ambient d) : 0 ≤ H ξ := by
      dsimp only [H]
      rw [Complex.mul_re,(hPos ξ).2.symm,zero_mul,sub_zero]
      exact mul_nonneg (hPos ξ).1 (hρPos ξ).2
    have hHzero : H 0 = (∫ x, f x).re := by
      simp [H,hFρzero,sampling_angular_zero]
    have hHL : (∫⁻ ξ, ENNReal.ofReal (H ξ) ∂μ) =
        ENNReal.ofReal ((∫ x, f x * ρ x).re) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hHInt (Filter.Eventually.of_forall hHPos)]
      apply congrArg ENNReal.ofReal
      exact (integral_re hInt).trans (congrArg Complex.re hEq)
    calc
      _ = ∫⁻ ξ in ({0} : Set (Ambient d)), ENNReal.ofReal (H ξ) ∂μ := by
        rw [lintegral_singleton,hHzero,mul_comm]
      _ ≤ ∫⁻ ξ, ENNReal.ofReal (H ξ) ∂μ := setLIntegral_le_lintegral _ _
      _ = _ := hHL
  have hlim := (ENNReal.continuous_ofReal.tendsto (1 : ℝ)).comp
    (sampling_re_mollified_tendsto_one f hf.1 hf.2.2.1)
  simpa using ge_of_tendsto hlim hEventually

/-- Per-test weak dual bound from the real nonnegative mollified Fourier
product, actual atom extraction and the true approximate-identity limit. -/
theorem exactSampling_atom_compactInterior_objective_le_one {d : ℕ} (K : SymmetricBody d)
    (μ : Measure (Ambient d)) (hμ : ExactSampling K μ) (ω : Ambient d)
    (f : Ambient d → ℂ)
    (hf : Admissible (interior ((2 : ℝ) • (K.1 : Set (Ambient d)))) f) :
    μ ({ω} : Set (Ambient d)) * ENNReal.ofReal ((∫ x, f x).re) ≤ 1 := by
  obtain ⟨hν,hAtom⟩ := exactSampling_shift_atom_to_zero K μ hμ ω
  rw [← hAtom]
  exact sampling_origin_compactInterior_objective_le_one K _ hν f hf

/-- The manuscript's full, nonattainment weak-dual atom bound on its
original full supremum, not merely a bound by reciprocal volume. -/
theorem exactSampling_atom_le_inv_turanConstant {d : ℕ} (K : SymmetricBody d)
    (μ : Measure (Ambient d)) (hμ : ExactSampling K μ) (ω : Ambient d) :
    μ ({ω} : Set (Ambient d)) ≤
      ENNReal.ofReal ((turanConstant ((2 : ℝ) • (K.1 : Set (Ambient d))))⁻¹) := by
  let S := (K.1 : Set (Ambient d))
  let U := (2 : ℝ) • S
  let T := turanConstant U
  let a := μ ({ω} : Set (Ambient d))
  change a ≤ ENNReal.ofReal T⁻¹
  have hVolumeAtom : a ≤ ENNReal.ofReal (((volume S).toReal)⁻¹) :=
    exactSampling_atom_le_inv_bodyVolume K μ hμ ω
  have haFinite : a ≠ ∞ := (hVolumeAtom.trans_lt ENNReal.ofReal_lt_top).ne
  by_cases ha : a = 0
  · simp [ha]
  let m := a.toReal
  have hm : 0 < m := ENNReal.toReal_pos ha haFinite
  have hT : 0 < T := (bodyAutocorrelation_identities K).1.trans_le (turanConstant_volume_bounds K).1
  have hOpen : turanConstant (interior U) = T := turanConstant_interior_double_eq K
  have hOpenNe : (ObjectiveValues (interior U)).Nonempty := by
    by_contra hne
    have hEmpty : ObjectiveValues (interior U) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hbad : T = 0 := hOpen.symm.trans (by rw [turanConstant,hEmpty,Real.sSup_empty])
    exact hT.ne' hbad
  have hUpper : T ≤ m⁻¹ := by
    rw [← hOpen]
    apply csSup_le hOpenNe
    rintro b ⟨f,hf,rfl⟩
    have hWeak := exactSampling_atom_compactInterior_objective_le_one K μ hμ ω f hf
    have hWeakReal : m * (ENNReal.ofReal ((∫ x, f x).re)).toReal ≤ 1 := by
      simpa only [m,a,ENNReal.toReal_mul,ENNReal.toReal_one] using ENNReal.toReal_mono
        ENNReal.one_ne_top hWeak
    have hRealLe : (∫ x, f x).re ≤ (ENNReal.ofReal ((∫ x, f x).re)).toReal := by
      by_cases h : 0 ≤ (∫ x, f x).re
      · rw [ENNReal.toReal_ofReal h]
      · exact (le_of_not_ge h).trans ENNReal.toReal_nonneg
    have hProd : m * (∫ x, f x).re ≤ 1 :=
      (mul_le_mul_of_nonneg_left hRealLe hm.le).trans hWeakReal
    rw [← one_div]
    exact (le_div_iff₀ hm).2 (by simpa [mul_comm] using hProd)
  have hmBound : m ≤ T⁻¹ := by
    have hTmul : T*m ≤ 1 := (le_div_iff₀ hm).1 (by simpa only [one_div] using hUpper)
    rw [← one_div]
    exact (le_div_iff₀ hT).2 (by simpa [mul_comm] using hTmul)
  rw [← ENNReal.ofReal_toReal haFinite]
  exact ENNReal.ofReal_le_ofReal hmBound

end TuranConvex
