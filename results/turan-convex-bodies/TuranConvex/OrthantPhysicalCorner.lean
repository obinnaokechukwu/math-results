module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

public section
open scoped ContDiff BigOperators
open MeasureTheory
namespace TuranConvex

/-- The lower endpoint and exact remainder after one angular integration by parts.
The strictly positive angular parameter is independent of the phase and amplitude. -/
theorem orthant_interval_ibp {L Λ : ℝ} (hL : 0 < L) (hΛ : 0 < Λ)
    (G : ℝ → ℝ) (a : ℝ → ℂ) {O : Set ℝ}
    (hO : IsOpen O) (hI : Set.Icc 0 L ⊆ O)
    (hG : ContDiffOn ℝ 2 G O) (ha : ContDiffOn ℝ 1 a O)
    (hG' : ∀ t ∈ Set.Icc 0 L, deriv G t ≠ 0)
    (hupper : a L = 0) :
    let phase := fun t : ℝ => Complex.exp (-Complex.I * (Λ : ℂ) * (G t : ℂ))
    let amplitude := fun t : ℝ => a t / (Complex.ofReal (deriv G t))
    (∫ t in (0 : ℝ)..L, phase t * a t) =
      (phase 0 * amplitude 0 + ∫ t in (0 : ℝ)..L, phase t * deriv amplitude t) /
        (Complex.I * (Λ : ℂ)) := by
  dsimp only
  let phase : ℝ → ℂ := fun t => Complex.exp (-Complex.I * (Λ : ℂ) * (G t : ℂ))
  let amplitude : ℝ → ℂ := fun t => a t / Complex.ofReal (deriv G t)
  let c : ℂ := -Complex.I * (Λ : ℂ)
  let v' : ℝ → ℂ := fun t => c * Complex.ofReal (deriv G t) * phase t
  let U := O ∩ (deriv G) ⁻¹' ({0} : Set ℝ)ᶜ
  have hDG : ContDiffOn ℝ 1 (deriv G) O :=
    hG.deriv_of_isOpen hO (by norm_num)
  have hU : IsOpen U :=
    hDG.continuousOn.isOpen_inter_preimage hO isClosed_singleton.isOpen_compl
  have hIU : Set.Icc 0 L ⊆ U := fun t ht => ⟨hI ht, hG' t ht⟩
  have hAU : ContDiffOn ℝ 1 amplitude U := by
    change ContDiffOn ℝ 1 (fun t => a t / Complex.ofReal (deriv G t)) U
    simp_rw [div_eq_mul_inv]
    have hd : ContDiffOn ℝ 1 (fun t => Complex.ofReal (deriv G t)) U :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (hDG.mono Set.inter_subset_left)
    exact (ha.mono Set.inter_subset_left).mul
      (hd.inv fun t ht => Complex.ofReal_ne_zero.mpr ht.2)
  have hφ : ∀ t ∈ Set.Icc 0 L, HasDerivAt phase (v' t) t := by
    intro t ht
    have hg : HasDerivAt G (deriv G t) t :=
      (((hG t (hI ht)).contDiffAt (hO.mem_nhds (hI ht))).differentiableAt
        (by norm_num)).hasDerivAt
    have h := (hg.ofReal_comp.const_mul c).cexp
    change HasDerivAt phase (c * Complex.ofReal (deriv G t) * phase t) t
    rw [mul_comm (c * Complex.ofReal (deriv G t))]
    exact h
  have hUI : Set.uIcc 0 L = Set.Icc 0 L := Set.uIcc_of_le hL.le
  have haCont : ContinuousOn amplitude (Set.uIcc 0 L) := by
    rw [hUI]
    exact hAU.continuousOn.mono hIU
  have hpCont : ContinuousOn phase (Set.uIcc 0 L) := by
    rw [hUI]
    exact fun t ht => (hφ t ht).continuousAt.continuousWithinAt
  have hadCont : ContinuousOn (deriv amplitude) (Set.uIcc 0 L) := by
    rw [hUI]
    exact (hAU.continuousOn_deriv_of_isOpen hU le_rfl).mono hIU
  have hvCont : ContinuousOn v' (Set.uIcc 0 L) := by
    have hq : ContinuousOn (fun t => Complex.ofReal (deriv G t)) (Set.uIcc 0 L) :=
      Complex.continuous_ofReal.comp_continuousOn
        (hDG.continuousOn.mono (by rw [hUI]; exact hI))
    exact (continuousOn_const.mul hq).mul hpCont
  have hInterior : Set.Ioo (min 0 L) (max 0 L) ⊆ Set.Icc 0 L := by
    rw [min_eq_left hL.le, max_eq_right hL.le]
    exact Set.Ioo_subset_Icc_self
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    haCont hpCont
    (fun t ht => (((hAU t (hIU (hInterior ht))).contDiffAt
      (hU.mem_nhds (hIU (hInterior ht)))).differentiableAt (by norm_num)).hasDerivAt)
    (fun t ht => hφ t (hInterior ht))
    hadCont.intervalIntegrable hvCont.intervalIntegrable
  have hleft : (∫ t in (0 : ℝ)..L, amplitude t * v' t) =
      c * ∫ t in (0 : ℝ)..L, phase t * a t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [hUI] at ht
    have hn : Complex.ofReal (deriv G t) ≠ 0 := Complex.ofReal_ne_zero.mpr (hG' t ht)
    dsimp [amplitude, v']
    field_simp
  have hright : (∫ t in (0 : ℝ)..L, deriv amplitude t * phase t) =
      ∫ t in (0 : ℝ)..L, phase t * deriv amplitude t := by
    apply intervalIntegral.integral_congr
    intro t _
    exact mul_comm _ _
  have hzero : amplitude L = 0 := by simp [amplitude, hupper]
  rw [hleft, hright, hzero, zero_mul, zero_sub] at hibp
  change (∫ t in (0 : ℝ)..L, phase t * a t) =
    (phase 0 * amplitude 0 + ∫ t in (0 : ℝ)..L, phase t * deriv amplitude t) /
      (Complex.I * (Λ : ℂ))
  rw [eq_div_iff (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hΛ.ne'))]
  dsimp only [c] at hibp
  linear_combination -hibp


/-- Peel one actual restricted coordinate measure from a joint box integral.
The integrand is not assumed to factor, and the coordinate is arbitrary. -/
theorem orthant_box_integral_peel {m : ℕ} (L : Fin (m + 1) → ℝ)
    (i : Fin (m + 1)) (f : (Fin (m + 1) → ℝ) → ℂ)
    (hf : Integrable f (Measure.pi fun j =>
      (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) (L j)))) :
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    (∫ x, f x ∂(Measure.pi fun j =>
      (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) (L j)))) =
      ∫ y, (∫ t, f (e.symm (t, y)) ∂((volume : Measure ℝ).restrict (Set.Icc 0 (L i))))
        ∂(Measure.pi fun j : Fin m =>
          (volume : Measure ℝ).restrict (Set.Icc 0 (L (i.succAbove j)))) := by
  let μ : Fin (m + 1) → Measure ℝ := fun j => volume.restrict (Set.Icc 0 (L j))
  let ν : Measure (Fin m → ℝ) := Measure.pi (fun j => μ (i.succAbove j))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
  change (∫ x, f x ∂Measure.pi μ) =
    ∫ y, (∫ t, f (e.symm (t, y)) ∂μ i) ∂ν
  have he : MeasurePreserving e (Measure.pi μ) ((μ i).prod ν) :=
    MeasureTheory.measurePreserving_piFinSuccAbove μ i
  have hs : MeasurePreserving e.symm ((μ i).prod ν) (Measure.pi μ) :=
    MeasurePreserving.symm e he
  exact (hs.integral_comp' f).symm.trans
    (integral_prod_symm (fun z => f (e.symm z)) (hs.integrable_comp_of_integrable hf))


/-- The actual finite product of the closed restricted coordinate measures. -/
noncomputable def orthantBoxMeasure {n : ℕ} (L : Fin n → ℝ) :
    Measure (Fin n → ℝ) :=
  Measure.pi fun j => (volume : Measure ℝ).restrict (Set.Icc 0 (L j))

/-- Restore coordinate i with value t, leaving the remaining coordinates unchanged. -/
noncomputable def orthantInsert {m : ℕ} (i : Fin (m + 1))
    (t : ℝ) (y : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm (t, y)

/-- The actual ordinary derivative in the selected coordinate. -/
noncomputable def orthantPartial {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (i : Fin (m + 1)) (F : (Fin (m + 1) → ℝ) → E)
    (x : Fin (m + 1) → ℝ) : E :=
  deriv (fun t => F (orthantInsert i t (fun j => x (i.succAbove j)))) (x i)

noncomputable def orthantPhase (Λ z : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (Λ : ℂ) * (z : ℂ))

noncomputable def orthantOscIntegral {n : ℕ} (Λ : ℝ) (L : Fin n → ℝ)
    (G : (Fin n → ℝ) → ℝ) (A : (Fin n → ℝ) → ℂ) : ℂ :=
  ∫ x, orthantPhase Λ (G x) * A x ∂orthantBoxMeasure L

noncomputable def orthantQuotient {m : ℕ} (i : Fin (m + 1))
    (G : (Fin (m + 1) → ℝ) → ℝ) (A : (Fin (m + 1) → ℝ) → ℂ)
    (x : Fin (m + 1) → ℝ) : ℂ :=
  A x / Complex.ofReal (orthantPartial i G x)

noncomputable def orthantBoundary {m : ℕ} (i : Fin (m + 1))
    (G : (Fin (m + 1) → ℝ) → ℝ) (A : (Fin (m + 1) → ℝ) → ℂ)
    (y : Fin m → ℝ) : ℂ :=
  orthantQuotient i G A (orthantInsert i 0 y)

noncomputable def orthantBulk {m : ℕ} (i : Fin (m + 1))
    (G : (Fin (m + 1) → ℝ) → ℝ) (A : (Fin (m + 1) → ℝ) → ℂ) :
    (Fin (m + 1) → ℝ) → ℂ :=
  orthantPartial i (orthantQuotient i G A)

private theorem orthantInsert_same {m : ℕ} (i : Fin (m + 1)) (t : ℝ)
    (y : Fin m → ℝ) : orthantInsert i t y i = t := by
  change Fin.insertNth (α := fun _ => ℝ) i t y i = t
  simp

private theorem orthantInsert_above {m : ℕ} (i : Fin (m + 1)) (t : ℝ)
    (y : Fin m → ℝ) (j : Fin m) : orthantInsert i t y (i.succAbove j) = y j := by
  change Fin.insertNth (α := fun _ => ℝ) i t y (i.succAbove j) = y j
  simp

private theorem orthantInsert_affine {m : ℕ} (i : Fin (m + 1)) (t : ℝ)
    (y : Fin m → ℝ) :
    orthantInsert i t y = orthantInsert i 0 y + t • (Pi.single i 1 : Fin (m + 1) → ℝ) := by
  ext j
  suffices H : ∀ j, orthantInsert i t y j =
      (orthantInsert i 0 y + t • (Pi.single i 1 : Fin (m + 1) → ℝ)) j from H j
  rw [i.forall_iff_succAbove]
  constructor
  · simp [orthantInsert_same]
  · intro k
    simp [orthantInsert_above]

private theorem orthantPartial_on_slice {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (i : Fin (m + 1)) (F : (Fin (m + 1) → ℝ) → E)
    (t : ℝ) (y : Fin m → ℝ) :
    orthantPartial i F (orthantInsert i t y) = deriv (fun r => F (orthantInsert i r y)) t := by
  simp only [orthantPartial, orthantInsert_same, orthantInsert_above]

private theorem orthantPartial_eq_fderiv {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (i : Fin (m + 1)) (F : (Fin (m + 1) → ℝ) → E)
    (x : Fin (m + 1) → ℝ) (hF : DifferentiableAt ℝ F x) :
    orthantPartial i F x = fderiv ℝ F x (Pi.single i 1) := by
  let y : Fin m → ℝ := fun j => x (i.succAbove j)
  have hxi : orthantInsert i (x i) y = x := by
    funext j
    suffices H : ∀ k, orthantInsert i (x i) y k = x k from H j
    rw [i.forall_iff_succAbove]
    constructor
    · simp [orthantInsert_same]
    · intro k
      simp [orthantInsert_above, y]
  have hj : HasDerivAt (fun t : ℝ => orthantInsert i t y) (Pi.single i 1) (x i) := by
    rw [show (fun t => orthantInsert i t y) = fun t =>
        orthantInsert i 0 y + t • (Pi.single i 1 : Fin (m + 1) → ℝ)
      from funext fun t => orthantInsert_affine i t y]
    simpa only [id, one_smul] using
      ((hasDerivAt_id (x i)).smul_const (Pi.single i 1 : Fin (m + 1) → ℝ)).const_add
        (orthantInsert i 0 y)
  have hfd : HasFDerivAt F (fderiv ℝ F x) (orthantInsert i (x i) y) := by
    rw [hxi]
    exact hF.hasFDerivAt
  exact (hfd.comp_hasDerivAt (x i) hj).deriv

private theorem orthantBoxMeasure_eq_restrict {n : ℕ} (L : Fin n → ℝ) :
    orthantBoxMeasure L = volume.restrict (Set.pi Set.univ fun j => Set.Icc 0 (L j)) := by
  rw [volume_pi, Measure.restrict_pi_pi]
  rfl

private theorem orthantBox_integrable {n : ℕ} (L : Fin n → ℝ)
    (f : (Fin n → ℝ) → ℂ) (hf : ContinuousOn f (Set.pi Set.univ fun j => Set.Icc 0 (L j))) :
    Integrable f (orthantBoxMeasure L) := by
  rw [orthantBoxMeasure_eq_restrict]
  exact hf.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)

/-- One exact boundary–bulk step for an actual joint phase on a product box. -/
theorem orthant_one_step {m : ℕ} {Λ : ℝ} (hΛ : 0 < Λ)
    (L : Fin (m + 1) → ℝ) (hL : ∀ j, 0 < L j) (i : Fin (m + 1))
    (G : (Fin (m + 1) → ℝ) → ℝ) (A : (Fin (m + 1) → ℝ) → ℂ)
    {O : Set (Fin (m + 1) → ℝ)} (hO : IsOpen O)
    (hbox : (Set.pi Set.univ fun j => Set.Icc 0 (L j)) ⊆ O)
    (hG : ContDiffOn ℝ 2 G O) (hA : ContDiffOn ℝ 1 A O)
    (hG' : ∀ x ∈ (Set.pi Set.univ fun j => Set.Icc 0 (L j)), orthantPartial i G x ≠ 0)
    (hupper : ∀ x ∈ (Set.pi Set.univ fun j => Set.Icc 0 (L j)), x i = L i → A x = 0) :
    (Complex.I * (Λ : ℂ)) * orthantOscIntegral Λ L G A =
      orthantOscIntegral Λ (fun j => L (i.succAbove j))
        (fun y => G (orthantInsert i 0 y)) (orthantBoundary i G A) +
      orthantOscIntegral Λ L G (orthantBulk i G A) := by
  let B : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ fun j => Set.Icc 0 (L j)
  let Ly : Fin m → ℝ := fun j => L (i.succAbove j)
  let By : Set (Fin m → ℝ) := Set.pi Set.univ fun j => Set.Icc 0 (Ly j)
  let c : ℂ := Complex.I * (Λ : ℂ)
  let μi : Measure ℝ := volume.restrict (Set.Icc 0 (L i))
  let ν := orthantBoxMeasure Ly
  have hinsert : ∀ y ∈ By, ∀ t ∈ Set.Icc 0 (L i), orthantInsert i t y ∈ B := by
    intro y hy t ht j _
    suffices H : ∀ k, orthantInsert i t y k ∈ Set.Icc 0 (L k) from H j
    rw [i.forall_iff_succAbove]
    constructor
    · simpa only [orthantInsert_same] using ht
    · intro k
      simpa only [orthantInsert_above] using hy k (Set.mem_univ k)
  have hzero : (0 : ℝ) ∈ Set.Icc 0 (L i) := ⟨le_rfl, (hL i).le⟩
  have hphase : ContinuousOn (fun x => orthantPhase Λ (G x)) B := by
    have hp : Continuous (orthantPhase Λ) := by unfold orthantPhase; fun_prop
    exact hp.comp_continuousOn (hG.continuousOn.mono hbox)
  have hder : ContDiffOn ℝ 1 (orthantPartial i G) O := by
    apply ((hG.fderiv_of_isOpen hO (by norm_num)).clm_apply contDiffOn_const).congr
    intro x hx
    exact orthantPartial_eq_fderiv i G x
      (((hG x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by norm_num))
  let V := O ∩ orthantPartial i G ⁻¹' ({0} : Set ℝ)ᶜ
  have hV : IsOpen V :=
    hder.continuousOn.isOpen_inter_preimage hO isClosed_singleton.isOpen_compl
  have hBV : B ⊆ V := fun x hx => ⟨hbox hx, hG' x hx⟩
  have hquot : ContDiffOn ℝ 1 (orthantQuotient i G A) V := by
    unfold orthantQuotient
    simp_rw [div_eq_mul_inv]
    have hd : ContDiffOn ℝ 1 (fun x => Complex.ofReal (orthantPartial i G x)) V :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (hder.mono Set.inter_subset_left)
    exact (hA.mono Set.inter_subset_left).mul
      (hd.inv fun x hx => Complex.ofReal_ne_zero.mpr hx.2)
  have hbulk : ContinuousOn (orthantBulk i G A) B := by
    have hh := (hquot.continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply
      (continuousOn_const (c := (Pi.single i 1 : Fin (m + 1) → ℝ)))
    apply (hh.mono hBV).congr
    intro x hx
    exact orthantPartial_eq_fderiv i (orthantQuotient i G A) x
      (((hquot x (hBV hx)).contDiffAt (hV.mem_nhds (hBV hx))).differentiableAt (by norm_num))
  have hinsert0 : Continuous (orthantInsert i 0) := by
    rw [continuous_pi_iff]
    refine i.forall_iff_succAbove.2 ⟨?_, ?_⟩
    · simp only [orthantInsert_same]
      exact continuous_const
    · intro j
      simp only [orthantInsert_above]
      exact continuous_apply j
  let f : (Fin (m + 1) → ℝ) → ℂ := fun x => orthantPhase Λ (G x) * A x
  let g : (Fin (m + 1) → ℝ) → ℂ := fun x => orthantPhase Λ (G x) * orthantBulk i G A x
  let b : (Fin m → ℝ) → ℂ := fun y => orthantPhase Λ (G (orthantInsert i 0 y)) *
    orthantBoundary i G A y
  have hf : Integrable f (orthantBoxMeasure L) :=
    orthantBox_integrable L f (hphase.mul (hA.continuousOn.mono hbox))
  have hg : Integrable g (orthantBoxMeasure L) :=
    orthantBox_integrable L g (hphase.mul hbulk)
  have hb : Integrable b ν := by
    apply orthantBox_integrable
    exact (hphase.mul (hquot.continuousOn.mono hBV)).comp hinsert0.continuousOn
      (fun y hy => hinsert y hy 0 hzero)
  have hpeel (F : (Fin (m + 1) → ℝ) → ℂ) (hF : Integrable F (orthantBoxMeasure L)) :
      (∫ x, F x ∂orthantBoxMeasure L) =
        ∫ y, (∫ t, F (orthantInsert i t y) ∂μi) ∂ν :=
    orthant_box_integral_peel L i F hF
  let _ : SigmaFinite ν := by dsimp [ν, orthantBoxMeasure]; infer_instance
  let _ : SigmaFinite μi := by dsimp [μi]; infer_instance
  have houter : Integrable (fun y => ∫ t, g (orthantInsert i t y) ∂μi) ν := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have he : MeasurePreserving e (orthantBoxMeasure L) (μi.prod ν) :=
      measurePreserving_piFinSuccAbove (fun j =>
        (volume : Measure ℝ).restrict (Set.Icc 0 (L j))) i
    exact ((MeasurePreserving.symm e he).integrable_comp_of_integrable hg).integral_prod_right
  have hfiber : ∀ y ∈ By,
      c * (∫ t, f (orthantInsert i t y) ∂μi) =
        b y + ∫ t, g (orthantInsert i t y) ∂μi := by
    intro y hy
    let s := fun t : ℝ => orthantInsert i t y
    let U := s ⁻¹' O
    have hs : ContDiff ℝ 2 s := by
      rw [show s = fun t => orthantInsert i 0 y + t • (Pi.single i 1 : Fin (m + 1) → ℝ)
        from funext fun t => orthantInsert_affine i t y]
      fun_prop
    have hU : IsOpen U := hO.preimage hs.continuous
    have hIU : Set.Icc 0 (L i) ⊆ U := fun t ht => hbox (hinsert y hy t ht)
    have hsG : ContDiffOn ℝ 2 (fun t => G (s t)) U :=
      hG.comp hs.contDiffOn (fun _ h => h)
    have hsA : ContDiffOn ℝ 1 (fun t => A (s t)) U :=
      hA.comp (hs.of_le (by norm_num)).contDiffOn (fun _ h => h)
    have hsG' : ∀ t ∈ Set.Icc 0 (L i), deriv (fun r => G (s r)) t ≠ 0 := by
      intro t ht
      rw [← orthantPartial_on_slice i G t y]
      exact hG' _ (hinsert y hy t ht)
    have hsA0 : A (s (L i)) = 0 :=
      hupper _ (hinsert y hy (L i) ⟨(hL i).le, le_rfl⟩) (orthantInsert_same i (L i) y)
    have hh := orthant_interval_ibp (hL i) hΛ (fun t => G (s t)) (fun t => A (s t))
      hU hIU hsG hsA hsG' hsA0
    dsimp only at hh
    have hqeq : (fun t => A (s t) / Complex.ofReal (deriv (fun r => G (s r)) t)) =
        (fun t => orthantQuotient i G A (s t)) := by
      funext t
      unfold orthantQuotient
      rw [orthantPartial_on_slice]
    rw [eq_div_iff (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hΛ.ne'))] at hh
    have hbulk_eq : ∀ t, deriv (fun r => orthantQuotient i G A (s r)) t =
        orthantBulk i G A (s t) := fun t => (orthantPartial_on_slice i _ t y).symm
    change c * (∫ t in Set.Icc (0 : ℝ) (L i), f (s t)) =
      b y + ∫ t in Set.Icc (0 : ℝ) (L i), g (s t)
    simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hL i).le]
    change c * (∫ t in (0 : ℝ)..L i, f (s t)) =
      orthantPhase Λ (G (s 0)) * orthantQuotient i G A (s 0) +
        ∫ t in (0 : ℝ)..L i, orthantPhase Λ (G (s t)) * orthantBulk i G A (s t)
    rw [hqeq, congrFun hqeq 0] at hh
    simpa only [c, orthantPhase, f, hbulk_eq, mul_comm c] using hh
  have hByAE : ∀ᵐ y ∂ν, y ∈ By := by
    rw [show ν = volume.restrict By by exact orthantBoxMeasure_eq_restrict Ly]
    exact ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
  change c * (∫ x, f x ∂orthantBoxMeasure L) = (∫ y, b y ∂ν) + ∫ x, g x ∂orthantBoxMeasure L
  rw [hpeel f hf, hpeel g hg, ← integral_const_mul, ← integral_add hb houter]
  exact integral_congr_ae (hByAE.mono hfiber)

private theorem readyInsert_zero_contDiff {m : ℕ} (i : Fin (m + 1)) (q : ℕ∞ω) :
    ContDiff ℝ q (orthantInsert i 0) := by
  rw [contDiff_pi]
  refine i.forall_iff_succAbove.2 ⟨?_, ?_⟩
  · simp only [orthantInsert_same]
    exact contDiff_const
  · intro j
    simp only [orthantInsert_above]
    exact contDiff_apply ℝ (fun _ : Fin m => ℝ) j

/-- Joint regularity of the true scalar coordinate derivative, not a family of
unrelated line derivatives. -/
theorem orthantPartial_contDiffOn {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {q : ℕ∞ω} (i : Fin (m + 1))
    (F : (Fin (m + 1) → ℝ) → E) {O : Set (Fin (m + 1) → ℝ)} (hO : IsOpen O)
    (hF : ContDiffOn ℝ (q + 1) F O) :
    ContDiffOn ℝ q (orthantPartial i F) O := by
  apply ((hF.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const).congr
  intro x hx
  have hc : ContDiffAt ℝ 1 F x := (hF.of_le (by simp) x hx).contDiffAt (hO.mem_nhds hx)
  exact orthantPartial_eq_fderiv i F x hc.differentiableAt_one

/-- A bulk derivative is actually zero on an open collar. This is valid even
at relative boundaries of the closed face, since the collar is ambient-open. -/
theorem orthantBulk_zero_on_open {m : ℕ} (i : Fin (m + 1))
    (G : (Fin (m + 1) → ℝ) → ℝ) (A : (Fin (m + 1) → ℝ) → ℂ)
    {U : Set (Fin (m + 1) → ℝ)} (hU : IsOpen U)
    (hA : ∀ z ∈ U, A z = 0) {x : Fin (m + 1) → ℝ} (hx : x ∈ U) :
    orthantBulk i G A x = 0 := by
  let y : Fin m → ℝ := fun j => x (i.succAbove j)
  let s : ℝ → (Fin (m + 1) → ℝ) := fun t => orthantInsert i t y
  have hex : s (x i) = x := by
    funext j
    suffices H : ∀ k, orthantInsert i (x i) y k = x k from H j
    rw [i.forall_iff_succAbove]
    constructor
    · simp only [orthantInsert_same]
    · intro k
      simp only [orthantInsert_above, y]
  have hs : Continuous s := by
    rw [show s = fun t => orthantInsert i 0 y + t • (Pi.single i 1 : Fin (m + 1) → ℝ)
      from funext fun t => orthantInsert_affine i t y]
    fun_prop
  have hm : s ⁻¹' U ∈ nhds (x i) := (hU.preimage hs).mem_nhds (by simpa only [Set.mem_preimage, hex] using hx)
  have he : (fun t => orthantQuotient i G A (s t)) =ᶠ[nhds (x i)] (fun _ => (0 : ℂ)) := by
    filter_upwards [hm] with t ht
    simp only [orthantQuotient, hA (s t) ht, zero_div]
  exact he.deriv_eq.trans (deriv_const _ _)

/-- One coordinate update preserves genuine joint smoothness on an actual
open nonzero-derivative neighborhood and preserves each upper collar. -/
theorem orthantBulk_regular_open_collar {m : ℕ} {p : ℕ∞ω}
    (i : Fin (m + 1)) (L : Fin (m + 1) → ℝ) (ε : ℝ)
    (G : (Fin (m + 1) → ℝ) → ℝ) (A : (Fin (m + 1) → ℝ) → ℂ)
    {O : Set (Fin (m + 1) → ℝ)} (hO : IsOpen O)
    (hG : ContDiffOn ℝ (p + 1 + 1) G O) (hA : ContDiffOn ℝ (p + 1) A O)
    (hc : ∀ x ∈ O, ∀ j, L j - ε < x j → A x = 0) :
    let V := O ∩ (orthantPartial i G) ⁻¹' ({0} : Set ℝ)ᶜ
    IsOpen V ∧ ContDiffOn ℝ (p + 1) (orthantQuotient i G A) V ∧
      ContDiffOn ℝ p (orthantBulk i G A) V ∧
      (∀ x ∈ V, ∀ j, L j - ε < x j → orthantBulk i G A x = 0) ∧
      ContDiffOn ℝ (p + 1) (orthantBoundary i G A) (orthantInsert i 0 ⁻¹' V) := by
  let V := O ∩ (orthantPartial i G) ⁻¹' ({0} : Set ℝ)ᶜ
  have hd := orthantPartial_contDiffOn i G hO hG
  have hV : IsOpen V :=
    hd.continuousOn.isOpen_inter_preimage hO isClosed_singleton.isOpen_compl
  have hQ : ContDiffOn ℝ (p + 1) (orthantQuotient i G A) V := by
    unfold orthantQuotient
    simp_rw [div_eq_mul_inv]
    have hD : ContDiffOn ℝ (p + 1) (fun x => Complex.ofReal (orthantPartial i G x)) V :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (hd.mono Set.inter_subset_left)
    exact (hA.mono Set.inter_subset_left).mul
      (hD.inv fun x hx => Complex.ofReal_ne_zero.mpr hx.2)
  refine ⟨hV, hQ, orthantPartial_contDiffOn i _ hV hQ, ?_, ?_⟩
  · intro x hx j hj
    let U := O ∩ (fun y : Fin (m + 1) → ℝ => y j) ⁻¹' Set.Ioi (L j - ε)
    have hU : IsOpen U := hO.inter (isOpen_Ioi.preimage (continuous_apply j))
    exact orthantBulk_zero_on_open i G A hU (fun z hz => hc z hz.1 j hz.2) ⟨hx.1, hj⟩
  · change ContDiffOn ℝ (p + 1) (fun y => orthantQuotient i G A (orthantInsert i 0 y))
      (orthantInsert i 0 ⁻¹' V)
    exact hQ.comp (readyInsert_zero_contDiff i (p + 1)).contDiffOn
      (show Set.MapsTo (orthantInsert i 0) (orthantInsert i 0 ⁻¹' V) V from fun _ hx => hx)


/-- One-step hypotheses in the exact form needed by the face identity. -/
def OrthantNodeReady {n : ℕ} (i : Fin (n + 1)) (L : Fin (n + 1) → ℝ)
    (G : (Fin (n + 1) → ℝ) → ℝ) (A : (Fin (n + 1) → ℝ) → ℂ) : Prop :=
  (∀ j, 0 < L j) ∧
    ∃ O : Set (Fin (n + 1) → ℝ),
      IsOpen O ∧ (Set.pi Set.univ fun j => Set.Icc 0 (L j)) ⊆ O ∧
      ContDiffOn ℝ 2 G O ∧ ContDiffOn ℝ 1 A O ∧
      (∀ x ∈ (Set.pi Set.univ fun j => Set.Icc 0 (L j)), orthantPartial i G x ≠ 0) ∧
      ∀ x ∈ (Set.pi Set.univ fun j => Set.Icc 0 (L j)), x i = L i → A x = 0

/-- Follow the exact boundary/bulk operations along a fixed word. The cursor counts
surviving processed coordinates. True deletes the selected coordinate; false keeps
it and advances the cursor. The invalid-cursor branch is excluded by readiness. -/
noncomputable def orthantLeaf (Λ : ℝ) : List Bool → (n : ℕ) → ℕ →
    (Fin n → ℝ) → ((Fin n → ℝ) → ℝ) → ((Fin n → ℝ) → ℂ) → ℂ
  | [], _, _, L, G, A => orthantOscIntegral Λ L G A
  | _ :: _, 0, _, L, G, A => orthantOscIntegral Λ L G A
  | flag :: rest, n + 1, k, L, G, A =>
    if hk : k < n + 1 then
      let i : Fin (n + 1) := ⟨k, hk⟩
      if flag then
        orthantLeaf Λ rest n k (fun j => L (i.succAbove j))
          (fun y => G (orthantInsert i 0 y)) (orthantBoundary i G A)
      else orthantLeaf Λ rest (n + 1) (k + 1) L G (orthantBulk i G A)
    else orthantOscIntegral Λ L G A

/-- All internal nodes of the exact fold have the local input regularity.
This is finite analytic bookkeeping, not the asserted sum identity. -/
def OrthantFoldReady : ℕ → (n : ℕ) → ℕ →
    (Fin n → ℝ) → ((Fin n → ℝ) → ℝ) → ((Fin n → ℝ) → ℂ) → Prop
  | 0, _, _, _, _, _ => True
  | _ + 1, 0, _, _, _, _ => False
  | r + 1, n + 1, k, L, G, A =>
    ∃ hk : k < n + 1,
      let i : Fin (n + 1) := ⟨k, hk⟩
      OrthantNodeReady i L G A ∧
      OrthantFoldReady r n k (fun j => L (i.succAbove j))
        (fun y => G (orthantInsert i 0 y)) (orthantBoundary i G A) ∧
      OrthantFoldReady r (n + 1) (k + 1) L G (orthantBulk i G A)

/-- Exact finite face sum: each Boolean mask contributes once, and no bound
or phase factorization is assumed. -/
theorem orthant_fold_identity {Λ : ℝ} (hΛ : 0 < Λ) {r n k : ℕ}
    (L : Fin n → ℝ) (G : (Fin n → ℝ) → ℝ) (A : (Fin n → ℝ) → ℂ)
    (hready : OrthantFoldReady r n k L G A) :
    (Complex.I * (Λ : ℂ)) ^ r * orthantOscIntegral Λ L G A =
      ∑ w : Fin r → Bool, orthantLeaf Λ (List.ofFn w) n k L G A := by
  classical
  induction r generalizing n k with
  | zero =>
    simp [orthantLeaf]
  | succ r ih =>
    cases n with
    | zero => exact False.elim hready
    | succ n =>
      obtain ⟨hk, hnode, hb, ht⟩ := hready
      let i : Fin (n + 1) := ⟨k, hk⟩
      obtain ⟨hL, O, hO, hbox, hG, hA, hd, hupper⟩ := hnode
      have hstep := orthant_one_step hΛ L hL i G A hO hbox hG hA hd hupper
      let Lb : Fin n → ℝ := fun j => L (i.succAbove j)
      let Gb : (Fin n → ℝ) → ℝ := fun y => G (orthantInsert i 0 y)
      let Ab := orthantBoundary i G A
      let At := orthantBulk i G A
      let c : ℂ := Complex.I * (Λ : ℂ)
      change c * orthantOscIntegral Λ L G A =
        orthantOscIntegral Λ Lb Gb Ab + orthantOscIntegral Λ L G At at hstep
      have hB := ih (k := k) Lb Gb Ab hb
      have hT := ih (k := k + 1) L G At ht
      change c ^ r * orthantOscIntegral Λ Lb Gb Ab =
        ∑ w : Fin r → Bool, orthantLeaf Λ (List.ofFn w) n k Lb Gb Ab at hB
      change c ^ r * orthantOscIntegral Λ L G At =
        ∑ w : Fin r → Bool, orthantLeaf Λ (List.ofFn w) (n + 1) (k + 1) L G At at hT
      change c ^ (r + 1) * orthantOscIntegral Λ L G A = _
      rw [pow_succ, mul_assoc, hstep, mul_add, hB, hT]
      let e := Fin.consEquiv (fun _ : Fin (r + 1) => Bool)
      symm
      calc
        (∑ w : Fin (r + 1) → Bool,
            orthantLeaf Λ (List.ofFn w) (n + 1) k L G A) =
          ∑ z : Bool × (Fin r → Bool),
            orthantLeaf Λ (List.ofFn (e z)) (n + 1) k L G A :=
          (e.sum_comp (fun w => orthantLeaf Λ (List.ofFn w) (n + 1) k L G A)).symm
        _ = ∑ b : Bool, ∑ w : Fin r → Bool,
            orthantLeaf Λ (List.ofFn (Fin.cons b w)) (n + 1) k L G A :=
          Fintype.sum_prod_type _
        _ = _ := by
          rw [Fintype.sum_bool]
          simp [orthantLeaf, hk, i, Lb, Gb, Ab, At]

private noncomputable def readyDropInsertCLM {m : ℕ} (i : Fin (m + 1)) :
    (Fin m → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
  ContinuousLinearMap.pi (Fin.insertNth
    (α := fun _ => (Fin m → ℝ) →L[ℝ] ℝ) i 0 (fun j => ContinuousLinearMap.proj j))

private theorem readyDropInsertCLM_apply {m : ℕ} (i : Fin (m + 1))
    (y : Fin m → ℝ) : readyDropInsertCLM i y = orthantInsert i 0 y := by
  funext k
  suffices h : ∀ j, readyDropInsertCLM i y j = orthantInsert i 0 y j from h k
  rw [i.forall_iff_succAbove]
  constructor
  · simp [readyDropInsertCLM, orthantInsert_same]
  · intro j
    simp [readyDropInsertCLM, orthantInsert_above]

private theorem readyDropInsertCLM_single {m : ℕ} (i : Fin (m + 1))
    (j : Fin m) :
    readyDropInsertCLM i (Pi.single j (1 : ℝ)) = Pi.single (i.succAbove j) 1 := by
  rw [readyDropInsertCLM_apply]
  funext k
  suffices h : ∀ l, orthantInsert i 0 (Pi.single j (1 : ℝ)) l =
      (Pi.single (i.succAbove j) (1 : ℝ) : Fin (m + 1) → ℝ) l from h k
  rw [i.forall_iff_succAbove]
  constructor
  · simp [orthantInsert_same]
  · intro l
    by_cases hl : l = j
    · subst l
      simp [orthantInsert_above]
    · have hne : i.succAbove l ≠ i.succAbove j :=
        fun he => hl (i.succAbove_right_injective he)
      simp [orthantInsert_above, Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hne]

private theorem readyBoundaryPhaseDeriv {m : ℕ} (i : Fin (m + 1))
    (G : (Fin (m + 1) → ℝ) → ℝ) (y : Fin m → ℝ) (j : Fin m)
    (hG : DifferentiableAt ℝ G (orthantInsert i 0 y)) :
    fderiv ℝ (fun z => G (orthantInsert i 0 z)) y (Pi.single j 1) =
      fderiv ℝ G (orthantInsert i 0 y) (Pi.single (i.succAbove j) 1) := by
  have heq : (fun z => G (orthantInsert i 0 z)) = G ∘ readyDropInsertCLM i := by
    funext z
    simp only [Function.comp_apply, readyDropInsertCLM_apply]
  rw [heq]
  have hG' : HasFDerivAt G (fderiv ℝ G (orthantInsert i 0 y)) (readyDropInsertCLM i y) := by
    rw [readyDropInsertCLM_apply]
    exact hG.hasFDerivAt
  rw [(hG'.comp y (readyDropInsertCLM i).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, readyDropInsertCLM_single]


/-- A genuine local joint smoothness and fixed open-collar hypothesis implies
all branch-local readiness conditions for the ordered r-step mask fold.
The slope lower bound is on the compact box and need not have the same sign
in different coordinates. -/
theorem orthant_fold_ready_of_open_collar {r n k : ℕ} (hcount : k + r ≤ n)
    (L : Fin n → ℝ) (hL : ∀ j, 0 < L j)
    (G : (Fin n → ℝ) → ℝ) (A : (Fin n → ℝ) → ℂ)
    {O : Set (Fin n → ℝ)} (hO : IsOpen O)
    (hbox : (Set.pi Set.univ fun j => Set.Icc 0 (L j)) ⊆ O)
    (hG : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞ω) G O)
    (hA : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞ω) A O)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hslope : ∀ x ∈ (Set.pi Set.univ fun j => Set.Icc 0 (L j)), ∀ j : Fin n,
      c ≤ |fderiv ℝ G x (Pi.single j 1)|)
    (hcollar : ∀ x ∈ O, ∀ j : Fin n, L j - ε < x j → A x = 0) :
    OrthantFoldReady r n k L G A := by
  induction r generalizing n k with
  | zero => trivial
  | succ r ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hk : k < n + 1 := by omega
      let i : Fin (n + 1) := ⟨k, hk⟩
      let p : ℕ∞ω := ((r + 1 : ℕ) : ℕ∞ω)
      let B : Set (Fin (n + 1) → ℝ) := Set.pi Set.univ fun j => Set.Icc 0 (L j)
      let Lb : Fin n → ℝ := fun j => L (i.succAbove j)
      let Bb : Set (Fin n → ℝ) := Set.pi Set.univ fun j => Set.Icc 0 (Lb j)
      let V := O ∩ (orthantPartial i G) ⁻¹' ({0} : Set ℝ)ᶜ
      let Vb := orthantInsert i 0 ⁻¹' V
      have hpG : p + 1 + 1 = ((r + 1 + 2 : ℕ) : ℕ∞ω) := by
        dsimp only [p]
        exact_mod_cast (show (r + 1) + 1 + 1 = (r + 1) + 2 by rfl)
      have hpA : p + 1 = ((r + 1 + 1 : ℕ) : ℕ∞ω) := by
        dsimp only [p]
        exact_mod_cast (show (r + 1) + 1 = (r + 1) + 1 by rfl)
      have hGbig : ContDiffOn ℝ (p + 1 + 1) G O := by rw [hpG]; exact hG
      have hAbig : ContDiffOn ℝ (p + 1) A O := by rw [hpA]; exact hA
      have hGchild : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞ω) G O :=
        hG.of_le (by exact_mod_cast (show r + 2 ≤ r + 1 + 2 by omega))
      have hG2 : ContDiffOn ℝ 2 G O :=
        hG.of_le (by exact_mod_cast (show 2 ≤ r + 1 + 2 by omega))
      have hA1 : ContDiffOn ℝ 1 A O :=
        hA.of_le (by exact_mod_cast (show 1 ≤ r + 1 + 1 by omega))
      have hdiff (x) (hx : x ∈ O) : DifferentiableAt ℝ G x :=
        (((hG2.of_le (by norm_num)) x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt_one
      have hd : ∀ x ∈ B, orthantPartial i G x ≠ 0 := by
        intro x hx
        rw [orthantPartial_eq_fderiv i G x (hdiff x (hbox hx))]
        intro h0
        have hbad := hslope x hx i
        rw [h0, abs_zero] at hbad
        exact (not_lt_of_ge hbad) hc
      have hBV : B ⊆ V := fun x hx => ⟨hbox hx, hd x hx⟩
      have hnode : OrthantNodeReady i L G A := by
        refine ⟨hL, O, hO, hbox, hG2, hA1, hd, ?_⟩
        intro x hx heq
        exact hcollar x (hbox hx) i (by rw [heq]; linarith)
      have ⟨hV, _, hBulk, htCollar, hBound⟩ :=
        orthantBulk_regular_open_collar (p := p) i L ε G A hO hGbig hAbig hcollar
      have hI0 : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞ω) (orthantInsert i 0) :=
        readyInsert_zero_contDiff i _
      have hVb : IsOpen Vb := hV.preimage hI0.continuous
      have hboxB (y) (hy : y ∈ Bb) : orthantInsert i 0 y ∈ B := by
        intro l _
        suffices hh : ∀ j, orthantInsert i 0 y j ∈ Set.Icc 0 (L j) from hh l
        rw [i.forall_iff_succAbove]
        constructor
        · simpa only [orthantInsert_same] using
            (show (0 : ℝ) ∈ Set.Icc 0 (L i) from ⟨le_rfl, (hL i).le⟩)
        · intro j
          simpa only [orthantInsert_above] using hy j (Set.mem_univ j)
      have hBVb : Bb ⊆ Vb := fun y hy => hBV (hboxB y hy)
      have hbG : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞ω)
          (fun y => G (orthantInsert i 0 y)) Vb :=
        hGchild.comp hI0.contDiffOn (fun _ hy => hy.1)
      have hbA : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞ω) (orthantBoundary i G A) Vb :=
        hBound.of_le (by change p ≤ p + 1; simp)
      have hbSlope : ∀ y ∈ Bb, ∀ j : Fin n,
          c ≤ |fderiv ℝ (fun y => G (orthantInsert i 0 y)) y (Pi.single j 1)| := by
        intro y hy j
        rw [readyBoundaryPhaseDeriv i G y j (hdiff _ (hbox (hboxB y hy)))]
        exact hslope _ (hboxB y hy) _
      have hbCollar : ∀ y ∈ Vb, ∀ j : Fin n, Lb j - ε < y j → orthantBoundary i G A y = 0 := by
        intro y hy j hstrip
        have hz := hcollar (orthantInsert i 0 y) hy.1 (i.succAbove j)
          (by simpa only [orthantInsert_above] using hstrip)
        simp only [orthantBoundary, orthantQuotient, hz, zero_div]
      change ∃ hi : k < n + 1, _
      refine ⟨hk, hnode, ?_, ?_⟩
      · exact ih (k := k) (by omega) Lb (fun j => hL (i.succAbove j))
          (fun y => G (orthantInsert i 0 y)) (orthantBoundary i G A)
          hVb hBVb hbG hbA hbSlope hbCollar
      · exact ih (k := k + 1) (by omega) L hL G (orthantBulk i G A)
          hV hBV (hGchild.mono Set.inter_subset_left) hBulk hslope htCollar

/-- Follow the same word as orthantLeaf, but at a terminal node with a
surviving processed coordinate apply the two genuine integral terms
from one more update in the first coordinate. -/
noncomputable def orthantLeafExtra (Λ : ℝ) : List Bool → (n : ℕ) → ℕ →
    (Fin n → ℝ) → ((Fin n → ℝ) → ℝ) → ((Fin n → ℝ) → ℂ) → ℂ
  | [], 0, _, _, _, _ => 0
  | [], n + 1, k, L, G, A =>
    if 0 < k then
      let i : Fin (n + 1) := 0
      orthantOscIntegral Λ (fun j => L (i.succAbove j))
          (fun y => G (orthantInsert i 0 y)) (orthantBoundary i G A) +
        orthantOscIntegral Λ L G (orthantBulk i G A)
    else 0
  | _ :: _, 0, _, _, _, _ => 0
  | flag :: rest, n + 1, k, L, G, A =>
    if hk : k < n + 1 then
      let i : Fin (n + 1) := ⟨k, hk⟩
      if flag then
        orthantLeafExtra Λ rest n k (fun j => L (i.succAbove j))
          (fun y => G (orthantInsert i 0 y)) (orthantBoundary i G A)
      else orthantLeafExtra Λ rest (n + 1) (k + 1) L G (orthantBulk i G A)
    else 0

/-- Readiness for the extra iteration: only terminal branches containing at
least one retained coordinate require an additional one-step hypothesis. -/
def OrthantExtraReady : ℕ → (n : ℕ) → ℕ →
    (Fin n → ℝ) → ((Fin n → ℝ) → ℝ) → ((Fin n → ℝ) → ℂ) → Prop
  | 0, 0, k, _, _, _ => k = 0
  | 0, _ + 1, k, L, G, A => 0 < k → OrthantNodeReady 0 L G A
  | _ + 1, 0, _, _, _, _ => False
  | r + 1, n + 1, k, L, G, A =>
    ∃ hk : k < n + 1,
      let i : Fin (n + 1) := ⟨k, hk⟩
      OrthantExtraReady r n k (fun j => L (i.succAbove j))
        (fun y => G (orthantInsert i 0 y)) (orthantBoundary i G A) ∧
      OrthantExtraReady r (n + 1) (k + 1) L G (orthantBulk i G A)

/-- Every nonleading word gains one further exact power of iΛ. -/
theorem orthant_leaf_extra_identity {Λ : ℝ} (hΛ : 0 < Λ) {r n k : ℕ}
    (L : Fin n → ℝ) (G : (Fin n → ℝ) → ℝ) (A : (Fin n → ℝ) → ℂ)
    (w : Fin r → Bool) (hword : 0 < k ∨ ∃ j, w j = false)
    (hready : OrthantExtraReady r n k L G A) :
    (Complex.I * (Λ : ℂ)) * orthantLeaf Λ (List.ofFn w) n k L G A =
      orthantLeafExtra Λ (List.ofFn w) n k L G A := by
  induction r generalizing n k with
  | zero =>
    have hk : 0 < k := hword.resolve_right (by rintro ⟨j, _⟩; exact Fin.elim0 j)
    cases n with
    | zero =>
      have hzero : k = 0 := hready
      exact (Nat.ne_of_gt hk hzero).elim
    | succ n =>
      have hnode : OrthantNodeReady 0 L G A := hready hk
      obtain ⟨hL, O, hO, hbox, hG, hA, hd, hupper⟩ := hnode
      simpa only [List.ofFn_zero, orthantLeaf, orthantLeafExtra, ite_eq_left hk] using
        orthant_one_step hΛ L hL 0 G A hO hbox hG hA hd hupper
  | succ r ih =>
    cases n with
    | zero => exact False.elim hready
    | succ n =>
      obtain ⟨hk, hb, ht⟩ := hready
      let i : Fin (n + 1) := ⟨k, hk⟩
      let wt : Fin r → Bool := fun j => w j.succ
      cases hw : w 0 with
      | false =>
        have hT := ih (k := k + 1) L G (orthantBulk i G A) wt
          (Or.inl (Nat.zero_lt_succ k)) ht
        simpa [List.ofFn_succ, hw, orthantLeaf, orthantLeafExtra, hk, wt, i] using hT
      | true =>
        have htail : 0 < k ∨ ∃ j, wt j = false := by
          refine hword.elim Or.inl ?_
          rintro ⟨j, hj⟩
          refine Fin.cases ?_ (fun l hl => Or.inr ⟨l, hl⟩) j hj
          intro h0
          rw [hw] at h0
          contradiction
        have hB := ih (k := k) (fun j => L (i.succAbove j))
          (fun y => G (orthantInsert i 0 y)) (orthantBoundary i G A) wt htail hb
        simpa [List.ofFn_succ, hw, orthantLeaf, orthantLeafExtra, hk, wt, i] using hB


/-- Exact finite-mask assembly: if the actual two terminal integrals in each
extra step have a uniform bound, the sum over all nonleading masks gains
one full power. The sole omitted term is the actual all-boundary leaf. -/
theorem orthant_fold_error_of_extra_bound {m : ℕ} {Λ : ℝ} (hΛ : 0 < Λ)
    (L : Fin m → ℝ) (G : (Fin m → ℝ) → ℝ) (A : (Fin m → ℝ) → ℂ)
    (hready : OrthantFoldReady m m 0 L G A)
    (hextra : OrthantExtraReady m m 0 L G A)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ w : Fin m → Bool,
      ‖orthantLeafExtra Λ (List.ofFn w) m 0 L G A‖ ≤ C) :
    ‖orthantOscIntegral Λ L G A -
        orthantLeaf Λ (List.ofFn (fun _ : Fin m => true)) m 0 L G A /
          (Complex.I * (Λ : ℂ)) ^ m‖ ≤
      (Fintype.card (Fin m → Bool) : ℝ) * C / Λ ^ (m + 1) := by
  classical
  let c : ℂ := Complex.I * (Λ : ℂ)
  let w₀ : Fin m → Bool := fun _ => true
  let S : Finset (Fin m → Bool) := Finset.univ.erase w₀
  let M : (Fin m → Bool) → ℂ := fun w => orthantLeaf Λ (List.ofFn w) m 0 L G A
  let R : (Fin m → Bool) → ℂ := fun w => orthantLeafExtra Λ (List.ofFn w) m 0 L G A
  let E := orthantOscIntegral Λ L G A - M w₀ / c ^ m
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hΛ.ne')
  have hcPow : c ^ m ≠ 0 := pow_ne_zero _ hc
  have hF : c ^ m * orthantOscIntegral Λ L G A = ∑ w, M w :=
    orthant_fold_identity hΛ L G A hready
  have hsum : (∑ w ∈ S, M w) + M w₀ = ∑ w, M w :=
    Finset.sum_erase_add _ _ (Finset.mem_univ w₀)
  have hE : c ^ m * E = ∑ w ∈ S, M w := by
    have hcancel : c ^ m * (M w₀ / c ^ m) = M w₀ := by
      rw [mul_comm, div_mul_cancel₀ _ hcPow]
    rw [show E = orthantOscIntegral Λ L G A - M w₀ / c ^ m from rfl,
      mul_sub, hcancel, hF, ← hsum, add_sub_cancel_right]
  have hR : ∀ w ∈ S, c * M w = R w := by
    intro w hw
    have hwne : w ≠ w₀ := (Finset.mem_erase.mp hw).1
    have hf : ∃ j, w j = false := by
      by_contra hno
      apply hwne
      funext j
      cases h : w j
      · exact False.elim (hno ⟨j, h⟩)
      · rfl
    exact orthant_leaf_extra_identity hΛ L G A w (Or.inr hf) hextra
  have hId : c ^ (m + 1) * E = ∑ w ∈ S, R w := by
    rw [pow_succ', mul_assoc, hE, Finset.mul_sum]
    exact Finset.sum_congr rfl hR
  have hnormc : ‖c‖ = Λ := by
    simp [c, abs_of_pos hΛ]
  have hcE : Λ ^ (m + 1) * ‖E‖ = ‖∑ w ∈ S, R w‖ := by
    rw [← hId, norm_mul, norm_pow, hnormc]
  have hcard : S.card ≤ Fintype.card (Fin m → Bool) :=
    Finset.card_le_univ S
  have hboundS : ‖∑ w ∈ S, R w‖ ≤ (Fintype.card (Fin m → Bool) : ℝ) * C :=
    calc
      ‖∑ w ∈ S, R w‖ ≤ ∑ w ∈ S, ‖R w‖ := norm_sum_le _ _
      _ ≤ ∑ _w ∈ S, C := Finset.sum_le_sum (fun w _ => hbound w)
      _ = (S.card : ℝ) * C := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC
  change ‖E‖ ≤ _
  apply (le_div_iff₀ (pow_pos hΛ _)).2
  rw [mul_comm, hcE]
  exact hboundS


/-- A genuine local joint smoothness and fixed open-collar hypothesis implies
all branch-local readiness conditions for the ordered r-step mask fold.
The slope lower bound is on the compact box and need not have the same sign
in different coordinates. -/
theorem orthant_fold_and_extra_ready_of_open_collar {r n k : ℕ} (hcount : k + r ≤ n)
    (L : Fin n → ℝ) (hL : ∀ j, 0 < L j)
    (G : (Fin n → ℝ) → ℝ) (A : (Fin n → ℝ) → ℂ)
    {O : Set (Fin n → ℝ)} (hO : IsOpen O)
    (hbox : (Set.pi Set.univ fun j => Set.Icc 0 (L j)) ⊆ O)
    (hG : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞ω) G O)
    (hA : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞ω) A O)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hslope : ∀ x ∈ (Set.pi Set.univ fun j => Set.Icc 0 (L j)), ∀ j : Fin n,
      c ≤ |fderiv ℝ G x (Pi.single j 1)|)
    (hcollar : ∀ x ∈ O, ∀ j : Fin n, L j - ε < x j → A x = 0) :
    OrthantFoldReady r n k L G A ∧ OrthantExtraReady r n k L G A := by
  induction r generalizing n k with
  | zero =>
    refine ⟨True.intro, ?_⟩
    cases n with
    | zero => exact Nat.eq_zero_of_le_zero hcount
    | succ n =>
      intro _
      let i : Fin (n + 1) := 0
      have hG2 : ContDiffOn ℝ 2 G O := hG
      have hA1 : ContDiffOn ℝ 1 A O := hA
      refine ⟨hL, O, hO, hbox, hG2, hA1, ?_, ?_⟩
      · intro x hx
        have hD : DifferentiableAt ℝ G x :=
          (((hG2.of_le (by norm_num)) x (hbox hx)).contDiffAt
            (hO.mem_nhds (hbox hx))).differentiableAt_one
        rw [orthantPartial_eq_fderiv i G x hD]
        intro hz
        have hbad := hslope x hx i
        rw [hz, abs_zero] at hbad
        exact (not_lt_of_ge hbad) hc
      · intro x hx heq
        exact hcollar x (hbox hx) i (by rw [heq]; linarith)
  | succ r ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hk : k < n + 1 := by omega
      let i : Fin (n + 1) := ⟨k, hk⟩
      let p : ℕ∞ω := ((r + 1 : ℕ) : ℕ∞ω)
      let B : Set (Fin (n + 1) → ℝ) := Set.pi Set.univ fun j => Set.Icc 0 (L j)
      let Lb : Fin n → ℝ := fun j => L (i.succAbove j)
      let Bb : Set (Fin n → ℝ) := Set.pi Set.univ fun j => Set.Icc 0 (Lb j)
      let V := O ∩ (orthantPartial i G) ⁻¹' ({0} : Set ℝ)ᶜ
      let Vb := orthantInsert i 0 ⁻¹' V
      have hpG : p + 1 + 1 = ((r + 1 + 2 : ℕ) : ℕ∞ω) := by
        dsimp only [p]
        exact_mod_cast (show (r + 1) + 1 + 1 = (r + 1) + 2 by rfl)
      have hpA : p + 1 = ((r + 1 + 1 : ℕ) : ℕ∞ω) := by
        dsimp only [p]
        exact_mod_cast (show (r + 1) + 1 = (r + 1) + 1 by rfl)
      have hGbig : ContDiffOn ℝ (p + 1 + 1) G O := by rw [hpG]; exact hG
      have hAbig : ContDiffOn ℝ (p + 1) A O := by rw [hpA]; exact hA
      have hGchild : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞ω) G O :=
        hG.of_le (by exact_mod_cast (show r + 2 ≤ r + 1 + 2 by omega))
      have hG2 : ContDiffOn ℝ 2 G O :=
        hG.of_le (by exact_mod_cast (show 2 ≤ r + 1 + 2 by omega))
      have hA1 : ContDiffOn ℝ 1 A O :=
        hA.of_le (by exact_mod_cast (show 1 ≤ r + 1 + 1 by omega))
      have hdiff (x) (hx : x ∈ O) : DifferentiableAt ℝ G x :=
        (((hG2.of_le (by norm_num)) x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt_one
      have hd : ∀ x ∈ B, orthantPartial i G x ≠ 0 := by
        intro x hx
        rw [orthantPartial_eq_fderiv i G x (hdiff x (hbox hx))]
        intro h0
        have hbad := hslope x hx i
        rw [h0, abs_zero] at hbad
        exact (not_lt_of_ge hbad) hc
      have hBV : B ⊆ V := fun x hx => ⟨hbox hx, hd x hx⟩
      have hnode : OrthantNodeReady i L G A := by
        refine ⟨hL, O, hO, hbox, hG2, hA1, hd, ?_⟩
        intro x hx heq
        exact hcollar x (hbox hx) i (by rw [heq]; linarith)
      have ⟨hV, _, hBulk, htCollar, hBound⟩ :=
        orthantBulk_regular_open_collar (p := p) i L ε G A hO hGbig hAbig hcollar
      have hI0 : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞ω) (orthantInsert i 0) :=
        readyInsert_zero_contDiff i _
      have hVb : IsOpen Vb := hV.preimage hI0.continuous
      have hboxB (y) (hy : y ∈ Bb) : orthantInsert i 0 y ∈ B := by
        intro l _
        suffices hh : ∀ j, orthantInsert i 0 y j ∈ Set.Icc 0 (L j) from hh l
        rw [i.forall_iff_succAbove]
        constructor
        · simpa only [orthantInsert_same] using
            (show (0 : ℝ) ∈ Set.Icc 0 (L i) from ⟨le_rfl, (hL i).le⟩)
        · intro j
          simpa only [orthantInsert_above] using hy j (Set.mem_univ j)
      have hBVb : Bb ⊆ Vb := fun y hy => hBV (hboxB y hy)
      have hbG : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞ω)
          (fun y => G (orthantInsert i 0 y)) Vb :=
        hGchild.comp hI0.contDiffOn (fun _ hy => hy.1)
      have hbA : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞ω) (orthantBoundary i G A) Vb :=
        hBound.of_le (by change p ≤ p + 1; simp)
      have hbSlope : ∀ y ∈ Bb, ∀ j : Fin n,
          c ≤ |fderiv ℝ (fun y => G (orthantInsert i 0 y)) y (Pi.single j 1)| := by
        intro y hy j
        rw [readyBoundaryPhaseDeriv i G y j (hdiff _ (hbox (hboxB y hy)))]
        exact hslope _ (hboxB y hy) _
      have hbCollar : ∀ y ∈ Vb, ∀ j : Fin n, Lb j - ε < y j → orthantBoundary i G A y = 0 := by
        intro y hy j hstrip
        have hz := hcollar (orthantInsert i 0 y) hy.1 (i.succAbove j)
          (by simpa only [orthantInsert_above] using hstrip)
        simp only [orthantBoundary, orthantQuotient, hz, zero_div]
      have hB := ih (k := k) (by omega) Lb (fun j => hL (i.succAbove j))
        (fun y => G (orthantInsert i 0 y)) (orthantBoundary i G A)
        hVb hBVb hbG hbA hbSlope hbCollar
      have hT := ih (k := k + 1) (by omega) L hL G (orthantBulk i G A)
        hV hBV (hGchild.mono Set.inter_subset_left) hBulk hslope htCollar
      exact ⟨⟨hk, hnode, hB.1, hT.1⟩, ⟨hk, hB.2, hT.2⟩⟩


/-- Uniform absolute control of an actual joint-phase face integral by a
pointwise amplitude bound, independently of Λ and without phase separability. -/
theorem orthantOscIntegral_norm_le {n : ℕ} (Λ : ℝ) (L : Fin n → ℝ)
    (G : (Fin n → ℝ) → ℝ) (A : (Fin n → ℝ) → ℂ) {C : ℝ}
    (hC : ∀ x ∈ (Set.pi Set.univ fun j => Set.Icc 0 (L j)), ‖A x‖ ≤ C) :
    ‖orthantOscIntegral Λ L G A‖ ≤ C * (orthantBoxMeasure L).real Set.univ := by
  let B : Set (Fin n → ℝ) := Set.pi Set.univ fun j => Set.Icc 0 (L j)
  let _ : IsFiniteMeasure (orthantBoxMeasure L) := by
    rw [orthantBoxMeasure_eq_restrict, isFiniteMeasure_restrict]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top.ne
  have hae : ∀ᵐ x ∂orthantBoxMeasure L, x ∈ B := by
    rw [orthantBoxMeasure_eq_restrict]
    exact ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
  apply norm_integral_le_of_norm_le_const
  filter_upwards [hae] with x hx
  have hp : ‖orthantPhase Λ (G x)‖ = 1 := by
    rw [orthantPhase, Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im]
  rw [norm_mul, hp, one_mul]
  exact hC x hx

private theorem orthant_insert_zero_mem_box {m : ℕ} (L : Fin (m + 1) → ℝ)
    (hL : ∀ j, 0 < L j) (i : Fin (m + 1)) {y : Fin m → ℝ}
    (hy : y ∈ (Set.pi Set.univ fun j => Set.Icc 0 (L (i.succAbove j)))) :
    orthantInsert i 0 y ∈ (Set.pi Set.univ fun j => Set.Icc 0 (L j)) := by
  intro l _
  suffices H : ∀ j, orthantInsert i 0 y j ∈ Set.Icc 0 (L j) from H l
  rw [i.forall_iff_succAbove]
  constructor
  · simpa only [orthantInsert_same] using
      (show (0 : ℝ) ∈ Set.Icc 0 (L i) from ⟨le_rfl, (hL i).le⟩)
  · intro j
    simpa only [orthantInsert_above] using hy j (Set.mem_univ j)

private theorem orthant_child_window_geometry {m : ℕ} (L : Fin (m + 1) → ℝ)
    (hL : ∀ j, 0 < L j) (i : Fin (m + 1)) (G : (Fin (m + 1) → ℝ) → ℝ)
    {O : Set (Fin (m + 1) → ℝ)} (hO : IsOpen O)
    (hbox : (Set.pi Set.univ fun j => Set.Icc 0 (L j)) ⊆ O)
    (hG : ContDiffOn ℝ 1 G O) {c : ℝ} (hc : 0 < c)
    (hslope : ∀ x ∈ (Set.pi Set.univ fun j => Set.Icc 0 (L j)), ∀ j,
      c ≤ |fderiv ℝ G x (Pi.single j 1)|) :
    let V := O ∩ (orthantPartial i G) ⁻¹' ({0} : Set ℝ)ᶜ
    let Vb := orthantInsert i 0 ⁻¹' V
    (Set.pi Set.univ fun j => Set.Icc 0 (L j)) ⊆ V ∧
    (Set.pi Set.univ fun j => Set.Icc 0 (L (i.succAbove j))) ⊆ Vb ∧
    (∀ y ∈ (Set.pi Set.univ fun j => Set.Icc 0 (L (i.succAbove j))), ∀ j,
      c ≤ |fderiv ℝ (fun z => G (orthantInsert i 0 z)) y (Pi.single j 1)|) := by
  have hdiff (x) (hx : x ∈ O) : DifferentiableAt ℝ G x :=
    ((hG x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt_one
  have hV : (Set.pi Set.univ fun j => Set.Icc 0 (L j)) ⊆
      O ∩ (orthantPartial i G) ⁻¹' ({0} : Set ℝ)ᶜ := by
    intro x hx
    refine ⟨hbox hx, ?_⟩
    change orthantPartial i G x ≠ 0
    rw [orthantPartial_eq_fderiv i G x (hdiff x (hbox hx))]
    intro he
    have ht := hslope x hx i
    rw [he, abs_zero] at ht
    exact (not_lt_of_ge ht) hc
  refine ⟨hV, fun y hy => hV (orthant_insert_zero_mem_box L hL i hy), ?_⟩
  intro y hy j
  have h := orthant_insert_zero_mem_box L hL i hy
  rw [readyBoundaryPhaseDeriv i G y j (hdiff _ (hbox h))]
  exact hslope _ h _

/-- A single physical derivative with u fixed equals the actual joint
Fréchet derivative in the vector (0,eᵢ). -/
private theorem orthantPartial_fiber_joint {m p : ℕ} (i : Fin (m + 1))
    (F : (Fin p → ℝ) × (Fin (m + 1) → ℝ) → ℂ)
    (u : Fin p → ℝ) (x : Fin (m + 1) → ℝ)
    (hF : DifferentiableAt ℝ F (u, x)) :
    orthantPartial i (fun y => F (u, y)) x =
      fderiv ℝ F (u, x) (0, Pi.single i 1) := by
  let y : Fin m → ℝ := fun j => x (i.succAbove j)
  have hxi : orthantInsert i (x i) y = x := by
    funext j
    suffices H : ∀ k, orthantInsert i (x i) y k = x k from H j
    rw [i.forall_iff_succAbove]
    constructor
    · simp only [orthantInsert_same]
    · intro k
      simp only [orthantInsert_above, y]
  have hj : HasDerivAt (fun t : ℝ => orthantInsert i t y) (Pi.single i 1) (x i) := by
    rw [show (fun t => orthantInsert i t y) = fun t =>
        orthantInsert i 0 y + t • (Pi.single i 1 : Fin (m + 1) → ℝ)
      from funext fun t => orthantInsert_affine i t y]
    simpa only [id, one_smul] using
      ((hasDerivAt_id (x i)).smul_const (Pi.single i 1 : Fin (m + 1) → ℝ)).const_add
        (orthantInsert i 0 y)
  have hpair : HasDerivAt (fun t : ℝ => (u, orthantInsert i t y))
      (0, Pi.single i 1) (x i) := HasDerivAt.prodMk (hasDerivAt_const (x i) u) hj
  have hfd : HasFDerivAt F (fderiv ℝ F (u, x)) (u, orthantInsert i (x i) y) := by
    rw [hxi]
    exact hF.hasFDerivAt
  exact (hfd.comp_hasDerivAt (x i) hpair).deriv

/-- The true two child amplitudes are jointly smooth through the exact
remaining orders on one shared open neighborhood for all u. -/
private theorem orthantParamChildren_regular {m p : ℕ} {q : ℕ∞ω}
    (i : Fin (m + 1)) (G : (Fin (m + 1) → ℝ) → ℝ)
    (A : (Fin p → ℝ) × (Fin (m + 1) → ℝ) → ℂ)
    {O : Set (Fin (m + 1) → ℝ)} (hO : IsOpen O)
    (hG : ContDiffOn ℝ (q + 1 + 1) G O)
    (hA : ContDiffOn ℝ (q + 1) A (Set.univ ×ˢ O)) :
    let V := O ∩ (orthantPartial i G) ⁻¹' ({0} : Set ℝ)ᶜ
    let Vb := orthantInsert i 0 ⁻¹' V
    IsOpen V ∧ IsOpen Vb ∧
      ContDiffOn ℝ (q + 1)
        (fun z : (Fin p → ℝ) × (Fin m → ℝ) => orthantBoundary i G (fun x => A (z.1, x)) z.2)
        (Set.univ ×ˢ Vb) ∧
      ContDiffOn ℝ q
        (fun z : (Fin p → ℝ) × (Fin (m + 1) → ℝ) => orthantBulk i G (fun x => A (z.1, x)) z.2)
        (Set.univ ×ˢ V) := by
  let V := O ∩ (orthantPartial i G) ⁻¹' ({0} : Set ℝ)ᶜ
  let Vb := orthantInsert i 0 ⁻¹' V
  let Q : (Fin p → ℝ) × (Fin (m + 1) → ℝ) → ℂ :=
    fun z => A z / Complex.ofReal (orthantPartial i G z.2)
  have hd := orthantPartial_contDiffOn i G hO hG
  have hV : IsOpen V :=
    hd.continuousOn.isOpen_inter_preimage hO isClosed_singleton.isOpen_compl
  have hVb : IsOpen Vb := hV.preimage (readyInsert_zero_contDiff i (q+1)).continuous
  have hW : IsOpen ((Set.univ : Set (Fin p → ℝ)) ×ˢ V) := isOpen_univ.prod hV
  have hq : ContDiffOn ℝ (q + 1) Q (Set.univ ×ˢ V) := by
    have hs : ContDiffOn ℝ (q + 1)
        (fun z : (Fin p → ℝ) × (Fin (m + 1) → ℝ) => orthantPartial i G z.2)
        (Set.univ ×ˢ V) :=
      hd.comp (contDiff_id.snd.contDiffOn) (fun _ hz => hz.2.1)
    have hd' := Complex.ofRealCLM.contDiff.comp_contDiffOn hs
    simp_rw [Q, div_eq_mul_inv]
    have hSub : (Set.univ : Set (Fin p → ℝ)) ×ˢ V ⊆ Set.univ ×ˢ O :=
      fun _ hz => ⟨hz.1, hz.2.1⟩
    exact (hA.mono hSub).mul
      (hd'.inv fun _ hz => Complex.ofReal_ne_zero.mpr hz.2.2)
  refine ⟨hV, hVb, ?_, ?_⟩
  · change ContDiffOn ℝ (q + 1)
      (fun z : (Fin p → ℝ) × (Fin m → ℝ) => Q (z.1, orthantInsert i 0 z.2))
      (Set.univ ×ˢ Vb)
    exact hq.comp ((contDiff_id.fst).prodMk
      ((readyInsert_zero_contDiff i (q + 1)).snd')).contDiffOn
      (fun _ hz => ⟨hz.1, hz.2⟩)
  · apply ((hq.fderiv_of_isOpen hW le_rfl).clm_apply contDiffOn_const).congr
    intro z hz
    have hQ1 : ContDiffAt ℝ 1 Q z := (hq.of_le (by simp) z hz).contDiffAt (hW.mem_nhds hz)
    exact orthantPartial_fiber_joint i Q z.1 z.2 hQ1.differentiableAt_one

/-- Continuity of the actual amplitude on the product compact set produces
one integral bound simultaneously in all real angular frequencies. -/
private theorem orthantOscIntegral_uniform_of_continuousOn {n p : ℕ}
    (L : Fin n → ℝ) (G : (Fin n → ℝ) → ℝ)
    (A : (Fin p → ℝ) × (Fin n → ℝ) → ℂ)
    {K : Set (Fin p → ℝ)} (hK : IsCompact K)
    (hA : ContinuousOn A (K ×ˢ Set.pi Set.univ fun j => Set.Icc 0 (L j))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ K, ∀ Λ : ℝ, ‖orthantOscIntegral Λ L G (fun x => A (u, x))‖ ≤ C := by
  let B : Set (Fin n → ℝ) := Set.pi Set.univ fun j => Set.Icc 0 (L j)
  have hBox : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨M, hM⟩ := (hK.prod hBox).exists_bound_of_continuousOn hA
  have hm : 0 ≤ (orthantBoxMeasure L).real Set.univ := ENNReal.toReal_nonneg
  refine ⟨max M 0 * (orthantBoxMeasure L).real Set.univ, mul_nonneg (le_max_right _ _) hm, ?_⟩
  intro u hu Λ
  exact orthantOscIntegral_norm_le Λ L G (fun x => A (u, x))
    (fun x hx => (hM (u, x) ⟨hu, hx⟩).trans (le_max_left _ _))


/-- In a fixed finite box, actual extra-step integrals have one common bound
for compact transverse parameters and every real angular frequency. The
input is genuine joint smoothness, not bounds on any derived amplitudes. -/
theorem orthant_leaf_extra_uniform_on_compact {r n k p : ℕ}
    (hcount : k + r ≤ n)
    (L : Fin n → ℝ) (hL : ∀ j, 0 < L j)
    (G : (Fin n → ℝ) → ℝ) (A : (Fin p → ℝ) × (Fin n → ℝ) → ℂ)
    {K : Set (Fin p → ℝ)} (hK : IsCompact K)
    {O : Set (Fin n → ℝ)} (hO : IsOpen O)
    (hbox : (Set.pi Set.univ fun j => Set.Icc 0 (L j)) ⊆ O)
    (hG : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞ω) G O)
    (hA : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞ω) A (Set.univ ×ˢ O))
    {c : ℝ} (hc : 0 < c)
    (hslope : ∀ x ∈ (Set.pi Set.univ fun j => Set.Icc 0 (L j)), ∀ j : Fin n,
      c ≤ |fderiv ℝ G x (Pi.single j 1)|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ K, ∀ Λ : ℝ, ∀ w : Fin r → Bool,
      ‖orthantLeafExtra Λ (List.ofFn w) n k L G (fun x => A (u, x))‖ ≤ C := by
  induction r generalizing n k with
  | zero =>
    cases n with
    | zero =>
      exact ⟨0, le_rfl, fun _ _ _ _ => by simp [orthantLeafExtra]⟩
    | succ n =>
      by_cases hk : 0 < k
      · let i : Fin (n + 1) := 0
        let V := O ∩ (orthantPartial i G) ⁻¹' ({0} : Set ℝ)ᶜ
        let Vb := orthantInsert i 0 ⁻¹' V
        let Lb : Fin n → ℝ := fun j => L (i.succAbove j)
        let Gb : (Fin n → ℝ) → ℝ := fun y => G (orthantInsert i 0 y)
        let Ab : (Fin p → ℝ) × (Fin n → ℝ) → ℂ :=
          fun z => orthantBoundary i G (fun x => A (z.1, x)) z.2
        let At : (Fin p → ℝ) × (Fin (n + 1) → ℝ) → ℂ :=
          fun z => orthantBulk i G (fun x => A (z.1, x)) z.2
        have hG1 : ContDiffOn ℝ 1 G O := hG.of_le (by norm_num)
        have ⟨hBV, hBVb, _⟩ := orthant_child_window_geometry L hL i G hO hbox hG1 hc hslope
        have ⟨_, _, hAb, hAt⟩ := orthantParamChildren_regular (q := 0) i G A hO hG hA
        obtain ⟨Cb, hCb, Hb⟩ := orthantOscIntegral_uniform_of_continuousOn Lb Gb Ab hK
          (hAb.continuousOn.mono fun _ hz => ⟨Set.mem_univ _, hBVb hz.2⟩)
        obtain ⟨Ct, hCt, Ht⟩ := orthantOscIntegral_uniform_of_continuousOn L G At hK
          (hAt.continuousOn.mono fun _ hz => ⟨Set.mem_univ _, hBV hz.2⟩)
        refine ⟨Cb + Ct, add_nonneg hCb hCt, ?_⟩
        intro u hu Λ w
        simp only [List.ofFn_zero, orthantLeafExtra, ite_eq_left hk]
        exact (norm_add_le _ _).trans (add_le_add (Hb u hu Λ) (Ht u hu Λ))
      · exact ⟨0, le_rfl, fun _ _ _ _ => by simp [orthantLeafExtra, hk]⟩
  | succ r ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hk : k < n + 1 := by omega
      let i : Fin (n + 1) := ⟨k, hk⟩
      let q : ℕ∞ω := ((r + 1 : ℕ) : ℕ∞ω)
      let V := O ∩ (orthantPartial i G) ⁻¹' ({0} : Set ℝ)ᶜ
      let Vb := orthantInsert i 0 ⁻¹' V
      let Lb : Fin n → ℝ := fun j => L (i.succAbove j)
      let Gb : (Fin n → ℝ) → ℝ := fun y => G (orthantInsert i 0 y)
      let Ab : (Fin p → ℝ) × (Fin n → ℝ) → ℂ :=
        fun z => orthantBoundary i G (fun x => A (z.1, x)) z.2
      let At : (Fin p → ℝ) × (Fin (n + 1) → ℝ) → ℂ :=
        fun z => orthantBulk i G (fun x => A (z.1, x)) z.2
      have hqG : q + 1 + 1 = ((r + 1 + 2 : ℕ) : ℕ∞ω) := by
        dsimp only [q]
        exact_mod_cast (show (r + 1) + 1 + 1 = (r + 1) + 2 by rfl)
      have hqA : q + 1 = ((r + 1 + 1 : ℕ) : ℕ∞ω) := by
        dsimp only [q]
        exact_mod_cast (show (r + 1) + 1 = (r + 1) + 1 by rfl)
      have hGbig : ContDiffOn ℝ (q + 1 + 1) G O := by rw [hqG]; exact hG
      have hAbig : ContDiffOn ℝ (q + 1) A (Set.univ ×ˢ O) := by rw [hqA]; exact hA
      have hG1 : ContDiffOn ℝ 1 G O :=
        hG.of_le (by exact_mod_cast (show 1 ≤ r + 1 + 2 by omega))
      have hGchild : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞ω) G O :=
        hG.of_le (by exact_mod_cast (show r + 2 ≤ r + 1 + 2 by omega))
      have ⟨hBV, hBVb, hbSlope⟩ := orthant_child_window_geometry L hL i G hO hbox hG1 hc hslope
      have ⟨hV, hVb, hAb, hAt⟩ := orthantParamChildren_regular i G A hO hGbig hAbig
      have hbG : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞ω) Gb Vb :=
        hGchild.comp (readyInsert_zero_contDiff i _).contDiffOn (fun _ hz => hz.1)
      have hbA : ContDiffOn ℝ q Ab (Set.univ ×ˢ Vb) := hAb.of_le (by simp)
      have hB := ih (k := k) (by omega) Lb (fun j => hL (i.succAbove j)) Gb Ab hVb hBVb
        hbG hbA hbSlope
      have hT := ih (k := k + 1) (by omega) L hL G At hV hBV
        (hGchild.mono Set.inter_subset_left) hAt hslope
      obtain ⟨Cb, hCb, Hb⟩ := hB
      obtain ⟨Ct, hCt, Ht⟩ := hT
      refine ⟨Cb + Ct, add_nonneg hCb hCt, ?_⟩
      intro u hu Λ w
      let wt : Fin r → Bool := fun j => w j.succ
      cases hw : w 0 with
      | false =>
        have h := (Ht u hu Λ wt).trans (le_add_of_nonneg_left hCb)
        simpa [List.ofFn_succ, hw, orthantLeafExtra, hk, wt, i, At] using h
      | true =>
        have h := (Hb u hu Λ wt).trans (le_add_of_nonneg_right hCt)
        simpa [List.ofFn_succ, hw, orthantLeafExtra, hk, wt, i, Lb, Gb, Ab] using h

/-- The all-boundary leaf is the signed product of literal corner slopes,
with no phase or amplitude surrogate and with the empty box convention. -/
theorem orthant_all_boundary_leaf {m : ℕ} (Λ : ℝ)
    (L : Fin m → ℝ) (G : (Fin m → ℝ) → ℝ) (A : (Fin m → ℝ) → ℂ)
    {O : Set (Fin m → ℝ)} (hO : IsOpen O) (h0 : (0 : Fin m → ℝ) ∈ O)
    (hG : ContDiffOn ℝ 1 G O)
    (hslope : ∀ j : Fin m, fderiv ℝ G 0 (Pi.single j 1) ≠ 0) :
    orthantLeaf Λ (List.ofFn (fun _ : Fin m => true)) m 0 L G A =
      orthantPhase Λ (G 0) * A 0 /
        (∏ j : Fin m, Complex.ofReal (fderiv ℝ G 0 (Pi.single j 1))) := by
  classical
  induction m with
  | zero =>
    simp only [List.ofFn_zero, orthantLeaf, orthantOscIntegral, orthantBoxMeasure,
      Fintype.prod_empty, div_one]
    rw [Measure.pi_of_empty _ (0 : Fin 0 → ℝ), integral_dirac]
  | succ m ih =>
    let i : Fin (m + 1) := 0
    let Lb : Fin m → ℝ := fun j => L (i.succAbove j)
    let Gb : (Fin m → ℝ) → ℝ := fun y => G (orthantInsert i 0 y)
    let Ab : (Fin m → ℝ) → ℂ := orthantBoundary i G A
    let V := orthantInsert i 0 ⁻¹' O
    have hi0 : orthantInsert i 0 (0 : Fin m → ℝ) = (0 : Fin (m + 1) → ℝ) := by
      funext l
      suffices H : ∀ k, orthantInsert i 0 (0 : Fin m → ℝ) k = 0 from H l
      rw [i.forall_iff_succAbove]
      constructor
      · simp only [orthantInsert_same]
      · intro j
        simp only [orthantInsert_above, Pi.zero_apply]
    have hI : ContDiff ℝ 1 (orthantInsert i 0) := readyInsert_zero_contDiff i 1
    have hV : IsOpen V := hO.preimage hI.continuous
    have hV0 : 0 ∈ V := by simpa only [V, Set.mem_preimage, hi0] using h0
    have hGb : ContDiffOn ℝ 1 Gb V :=
      hG.comp hI.contDiffOn (show Set.MapsTo (orthantInsert i 0) V O from fun _ hx => hx)
    have hD : DifferentiableAt ℝ G (0 : Fin (m + 1) → ℝ) :=
      ((hG 0 h0).contDiffAt (hO.mem_nhds h0)).differentiableAt_one
    have hDb (j : Fin m) : fderiv ℝ Gb 0 (Pi.single j 1) =
        fderiv ℝ G 0 (Pi.single (i.succAbove j) 1) := by
      have hh := readyBoundaryPhaseDeriv i G 0 j (by simpa only [hi0] using hD)
      simpa only [Gb, hi0] using hh
    have hslopeB (j : Fin m) : fderiv ℝ Gb 0 (Pi.single j 1) ≠ 0 :=
      (hDb j).trans_ne (hslope (i.succAbove j))
    have hchild := ih Lb Gb Ab hV hV0 hGb hslopeB
    have hAb : Ab 0 = A 0 / Complex.ofReal (fderiv ℝ G 0 (Pi.single i 1)) := by
      rw [show Ab 0 = orthantQuotient i G A (orthantInsert i 0 0) from rfl, hi0]
      simp only [orthantQuotient, orthantPartial_eq_fderiv i G 0 hD]
    have hGb0 : Gb 0 = G 0 := congrArg G hi0
    have hProd :
        (∏ j : Fin (m + 1), Complex.ofReal (fderiv ℝ G 0 (Pi.single j 1))) =
          Complex.ofReal (fderiv ℝ G 0 (Pi.single i 1)) *
            (∏ j : Fin m, Complex.ofReal (fderiv ℝ Gb 0 (Pi.single j 1))) := by
      rw [i.prod_univ_succAbove]
      congr 1
      exact Finset.prod_congr rfl (fun j _ => congrArg Complex.ofReal (hDb j).symm)
    have hLeaf : orthantLeaf Λ (List.ofFn (fun _ : Fin (m + 1) => true)) (m + 1) 0 L G A =
        orthantLeaf Λ (List.ofFn (fun _ : Fin m => true)) m 0 Lb Gb Ab := by
      rw [List.ofFn_succ]
      simp [orthantLeaf, i, Lb, Gb, Ab]
    rw [hLeaf, hchild, hAb, hGb0, hProd, mul_div_assoc, div_div]
    exact (mul_div_assoc _ _ _).symm

/-- Genuine joint-phase corner asymptotic with one extra uniform angular
power. The ambient open collar is fixed and shared across all u ∈ K. -/
theorem orthant_corner_uniform {m p : ℕ}
    (L : Fin m → ℝ) (hL : ∀ j, 0 < L j)
    (G : (Fin m → ℝ) → ℝ) (A : (Fin p → ℝ) × (Fin m → ℝ) → ℂ)
    {K : Set (Fin p → ℝ)} (hK : IsCompact K)
    {O : Set (Fin m → ℝ)} (hO : IsOpen O)
    (hbox : (Set.pi Set.univ fun j => Set.Icc 0 (L j)) ⊆ O)
    (hG : ContDiffOn ℝ ((m + 2 : ℕ) : ℕ∞ω) G O)
    (hA : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) A (Set.univ ×ˢ O))
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hslope : ∀ x ∈ (Set.pi Set.univ fun j => Set.Icc 0 (L j)), ∀ j : Fin m,
      c ≤ |fderiv ℝ G x (Pi.single j 1)|)
    (hcollar : ∀ u ∈ K, ∀ x ∈ O, ∀ j : Fin m, L j - ε < x j → A (u, x) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ K, ∀ Λ : ℝ, 1 ≤ Λ →
      ‖orthantOscIntegral Λ L G (fun x => A (u, x)) -
          orthantPhase Λ (G 0) * A (u, 0) /
            (((Complex.I * (Λ : ℂ)) ^ m) *
              (∏ j : Fin m, Complex.ofReal (fderiv ℝ G 0 (Pi.single j 1))))‖ ≤
        C / Λ ^ (m + 1) := by
  obtain ⟨M, hM, hbound⟩ := orthant_leaf_extra_uniform_on_compact
    (r := m) (k := 0) (by omega) L hL G A hK hO hbox hG hA hc hslope
  let C : ℝ := (Fintype.card (Fin m → Bool) : ℝ) * M
  refine ⟨C, mul_nonneg (Nat.cast_nonneg _) hM, ?_⟩
  intro u hu Λ hΛ
  have hΛ0 : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  have hAu : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) (fun x => A (u, x)) O :=
    hA.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (show Set.MapsTo (fun x => (u, x)) O (Set.univ ×ˢ O) from fun _ hx => ⟨Set.mem_univ u, hx⟩)
  have hcol : ∀ x ∈ O, ∀ j : Fin m, L j - ε < x j → A (u, x) = 0 :=
    hcollar u hu
  obtain ⟨hReady, hExtra⟩ := orthant_fold_and_extra_ready_of_open_collar
    (r := m) (k := 0) (by omega) L hL G (fun x => A (u, x)) hO hbox hG hAu hc hε hslope hcol
  have hE := orthant_fold_error_of_extra_bound hΛ0 L G (fun x => A (u, x))
    hReady hExtra hM (hbound u hu Λ)
  have h0 : (0 : Fin m → ℝ) ∈ (Set.pi Set.univ fun j => Set.Icc 0 (L j)) := by
    intro j _
    exact ⟨le_rfl, (hL j).le⟩
  have hSlope0 : ∀ j : Fin m, fderiv ℝ G 0 (Pi.single j 1) ≠ 0 := by
    intro j hzero
    have hf := hslope 0 h0 j
    rw [hzero, abs_zero] at hf
    exact (not_lt_of_ge hf) hc
  have hG1 : ContDiffOn ℝ 1 G O :=
    hG.of_le (by exact_mod_cast (show 1 ≤ m + 2 by omega))
  have hLead := orthant_all_boundary_leaf Λ L G (fun x => A (u, x)) hO (hbox h0) hG1 hSlope0
  rw [hLead, div_div, mul_comm (∏ j : Fin m, Complex.ofReal (fderiv ℝ G 0 (Pi.single j 1)))] at hE
  exact hE


end TuranConvex
