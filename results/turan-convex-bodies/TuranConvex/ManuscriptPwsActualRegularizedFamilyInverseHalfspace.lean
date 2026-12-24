module
public import TuranConvex.ManuscriptPwsActualHalfspaceInverse
public import TuranConvex.ManuscriptPwsRealBasisRegularizer
public import TuranConvex.ManuscriptPwsReciprocalScales

open Filter MeasureTheory Set
open scoped Topology

namespace TuranConvex

public theorem manuscript_pws_oriented_inverse_zero_from_actual_regularized_family
    {d : ℕ} (e : EuclideanSpace ℝ (Fin d)) {a : ℝ} (ha : 1 < a)
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (hf : StronglyMeasurable f) (hf₂ : MemLp f 2 volume)
    (hL1 : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Integrable (fun x => manuscript_pws_real_basis_regularizer b ε x * f x))
    (hZero : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ v : EuclideanSpace ℝ (Fin d), 0 < inner ℝ e v - 1 - 4*ε →
      (∫ x : EuclideanSpace ℝ (Fin d), Complex.exp ((inner ℝ x v : ℝ) * Complex.I) *
        (manuscript_pws_real_basis_regularizer b ε x * f x)) = 0) :
    (manuscript_literalFourier_actual_Lp2_equiv d).symm (hf₂.toLp f) =ᵐ[
      (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict {x | a < inner ℝ e x}]
      (fun _ => 0) := by
  let r := fun n => manuscript_pws_real_basis_regularizer b (manuscript_pws_scales n)
  have hr (n : ℕ) : StronglyMeasurable (r n) :=
    (manuscript_pws_real_basis_regularizer_continuous b (manuscript_pws_scales n)).stronglyMeasurable
  have hR (n : ℕ) := manuscript_pws_scales_pos_le_one n
  refine manuscript_pws_actual_inverse_zero_on_fixed_oriented_halfspace e a f r hf hf₂ hr
    (fun n x => manuscript_pws_real_basis_regularizer_norm_le_one b _ x)
    (fun x => (manuscript_pws_real_basis_regularizer_tendsto_one b x).comp
      manuscript_pws_scales_tendsto)
    (fun n => hL1 _ (hR n).1 (hR n).2)
    (fun n => manuscript_pws_real_basis_regularizer_memLp b _ f hf₂) ?_
  filter_upwards [manuscript_pws_strict_margin_eventually a ha] with n hn v hv
  exact hZero _ (hR n).1 (hR n).2 v (hn (inner ℝ e v) hv)

end TuranConvex
