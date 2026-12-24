module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import TuranConvex.ManuscriptActualOriginalGeometryReciprocalGap
import TuranConvex.ManuscriptActualGeometricRemainderModulus
import TuranConvex.ManuscriptActualGeometricQuadraticScaling
import TuranConvex.ManuscriptActualGeometricQuadraticUniformContinuity

open MeasureTheory Set Metric
open scoped ENNReal

namespace TuranConvex

/-- Line 1009 of the approved manuscript, under the already-proved
actual physical and inverse-support uniform pointwise expansions.
The original path K_s is retained, with its exact support H_s and
tangent derivative field G_s. The remaining input hypotheses are the
C¹ path's actual uniform bounds and convergence, not a volume identity. -/
public theorem manuscript_actual_original_geometry_path_variation
    {d : ℕ}
    (K : ℝ → Set (EuclideanSpace ℝ (Fin (d+1))))
    (F : ℝ → sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → ℝ)
    (G : ℝ → sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → EuclideanSpace ℝ (Fin (d+1)))
    (F₀ : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → ℝ)
    (G₀ : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → EuclideanSpace ℝ (Fin (d+1)))
    (B M δ₀ : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M) (hδ₀ : 0 < δ₀)
    (hF₀ : Measurable F₀) (hG₀ : Measurable G₀)
    (hF₀b : ∀ θ, |F₀ θ| ≤ B) (hG₀b : ∀ θ, ‖G₀ θ‖ ≤ M)
    (hK : ∀ s : ℝ, s ≠ 0 → IsCompact (K s) ∧ Convex ℝ (K s) ∧
      (∀ x ∈ K s, -x ∈ K s) ∧ (interior (K s)).Nonempty)
    (hNear : ∀ s : ℝ, s ≠ 0 → |s| < δ₀ →
      Measurable (F s) ∧ Measurable (G s) ∧
      (∀ θ, |F s θ| ≤ B) ∧ (∀ θ, ‖G s θ‖ ≤ M))
    (hFconv : ∀ η > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ θ, |F s θ-F₀ θ| < η)
    (hGconv : ∀ η > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ θ, ‖G s θ-G₀ θ‖ < η) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let b := μ.real (closedBall (0:E) 1)
    let D : ℝ := (d+1:ℕ)
    let H := fun (s : ℝ) (θ : sphere (0:E) 1) => sSup ((fun z : E => inner ℝ z (θ:E)) '' K s)
    let U := fun s θ => H s θ-1
    let Q := fun (f : sphere (0:E) 1 → ℝ) (g : sphere (0:E) 1 → E) =>
      D/2*(∫ θ,‖g θ‖^2 ∂σ)-D^2*((∫ θ,(f θ)^2 ∂σ)-(∫ θ,f θ ∂σ)^2)
    (∀ s : ℝ, s ≠ 0 → ∀ θ, H s θ = 1+s*F s θ) →
    (∀ e > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ θ : sphere (0:E) 1, ∃ ρ : ℝ,
        (∀ r : ℝ, 0 ≤ r → (r • (θ:E) ∈ K s ↔ r ≤ ρ)) ∧
        |ρ^(d+1)-(1+D*U s θ+(D*(D-1)/2)*(U s θ)^2-(D/2)*‖s • G s θ‖^2)| ≤ e*s^2) →
    (∀ e > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ θ : sphere (0:E) 1,
        |(H s θ ^ (d+1))⁻¹-(1-D*U s θ+(D*(D+1)/2)*(U s θ)^2)| ≤ e*s^2) →
    ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      |b/μ.real (K s)-(∫ θ,(H s θ ^ (d+1))⁻¹ ∂σ)-s^2*Q F₀ G₀| ≤ ε*s^2 := by
  intro E μ σ b D H U Q hSupport hPhysical hInverse ε hε
  let ell := D*B
  let q := D*(D-1)/2*B^2+D/2*M^2
  have hD : 1 ≤ D := by
    change (1:ℝ) ≤ (↑(d+1):ℝ)
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le d)
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hell : 0 ≤ ell := mul_nonneg hD0 hB
  have hq : 0 ≤ q := by
    dsimp [q]
    exact add_nonneg
      (mul_nonneg (div_nonneg (mul_nonneg hD0 (sub_nonneg.mpr hD)) zero_le_two) (sq_nonneg _))
      (mul_nonneg (div_nonneg hD0 zero_le_two) (sq_nonneg _))
  obtain ⟨e,he,δmod,hδmod,hMod⟩ := manuscript_actual_geometric_remainder_modulus ell q (ε/2)
    hell hq (half_pos hε)
  obtain ⟨δP,hδP,hPhys⟩ := hPhysical e he
  obtain ⟨δI,hδI,hInv⟩ := hInverse e he
  let A := D*M+4*D^2*B
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let η := (ε/2)/(A+1)
  have hA1 : 0 < A+1 := add_pos_of_nonneg_of_pos hA zero_lt_one
  have hη : 0 < η := div_pos (half_pos hε) hA1
  obtain ⟨δF,hδF,hFcl⟩ := hFconv η hη
  obtain ⟨δG,hδG,hGcl⟩ := hGconv η hη
  let δ := min δ₀ (min δmod (min δP (min δI (min δF δG))))
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδmod (lt_min hδP (lt_min hδI (lt_min hδF hδG))))
  refine ⟨δ,hδ,?_⟩
  intro s hs hsδ
  have hs₀ : |s| < δ₀ := hsδ.trans_le (min_le_left _ _)
  have hsRest := hsδ.trans_le (min_le_right δ₀ _)
  have hsmod : |s| < δmod := hsRest.trans_le (min_le_left _ _)
  have hsRest₂ := hsRest.trans_le (min_le_right δmod _)
  have hsP : |s| < δP := hsRest₂.trans_le (min_le_left _ _)
  have hsRest₃ := hsRest₂.trans_le (min_le_right δP _)
  have hsI : |s| < δI := hsRest₃.trans_le (min_le_left _ _)
  have hsRest₄ := hsRest₃.trans_le (min_le_right δI _)
  have hsF : |s| < δF := hsRest₄.trans_le (min_le_left _ _)
  have hsG : |s| < δG := hsRest₄.trans_le (min_le_right _ _)
  obtain ⟨hKs,hcs,hsym,hint⟩ := hK s hs
  obtain ⟨hFs,hGs,hFsb,hGsb⟩ := hNear s hs hs₀
  have hUeq : U s = fun θ => s*F s θ := by
    funext θ
    change H s θ-1 = s*F s θ
    rw [hSupport s hs θ]
    ring
  let gs := fun θ => s • G s θ
  have hUm : Measurable (U s) := by
    rw [hUeq]
    exact measurable_const.mul hFs
  have hgm : Measurable gs := by
    change Measurable (fun θ : sphere (0:E) 1 => (s:ℝ) • G s θ)
    exact hGs.const_smul s
  have hUb (θ : sphere (0:E) 1) : |U s θ| ≤ B*|s| := by
    rw [hUeq]
    change |s*F s θ| ≤ B*|s|
    rw [abs_mul,mul_comm |s|]
    exact mul_le_mul_of_nonneg_right (hFsb θ) (abs_nonneg s)
  have hgb (θ : sphere (0:E) 1) : ‖gs θ‖ ≤ M*|s| := by
    change ‖s • G s θ‖ ≤ M*|s|
    rw [norm_smul,Real.norm_eq_abs,mul_comm |s|]
    exact mul_le_mul_of_nonneg_right (hGsb θ) (abs_nonneg s)
  obtain ⟨hsmall,hrem⟩ := hMod |s| (abs_nonneg s) hsmod
  have hGap := manuscript_actual_original_geometry_reciprocal_gap
    (K s) hKs hcs hsym hint gs B M |s| e hgm hgb hUm hUb hsmall
    (by simpa only [sq_abs] using hPhys s hs hsP)
    (by simpa only [sq_abs] using hInv s hs hsI)
  let W := b/μ.real (K s)-(∫ θ,(H s θ ^ (d+1))⁻¹ ∂σ)
  have hW : |W-Q (U s) gs| ≤ (ε/2)*s^2 := by
    exact (show |W-Q (U s) gs| ≤ _ from hGap).trans
      (by simpa only [sq_abs] using hrem)
  have hScale : Q (U s) gs = s^2*Q (F s) (G s) := by
    rw [hUeq]
    exact manuscript_actual_geometric_quadratic_scaling (F s) (G s) s
  have hQc := manuscript_actual_geometric_quadratic_uniform_continuity
    (F s) F₀ (G s) G₀ B M η η hFs hF₀ hGs hG₀ hFsb hF₀b hGsb hG₀b
    (fun θ => (hFcl s hs hsF θ).le) (fun θ => (hGcl s hs hsG θ).le)
  have hηprod : η*(A+1) = ε/2 := div_mul_cancel₀ _ hA1.ne'
  have hQ : |Q (F s) (G s)-Q F₀ G₀| ≤ ε/2 := by
    calc
      _ ≤ D*M*η+4*D^2*B*η := hQc
      _ = η*A := by dsimp [A]; ring
      _ ≤ η*(A+1) := mul_le_mul_of_nonneg_left (show A ≤ A+1 from le_add_of_nonneg_right zero_le_one) hη.le
      _ = _ := hηprod
  change |W-s^2*Q F₀ G₀| ≤ ε*s^2
  have heq : W-s^2*Q F₀ G₀ =
      (W-Q (U s) gs)+s^2*(Q (F s) (G s)-Q F₀ G₀) := by
    rw [hScale]
    ring
  rw [heq]
  calc
    _ ≤ |W-Q (U s) gs|+|s^2*(Q (F s) (G s)-Q F₀ G₀)| := abs_add_le _ _
    _ ≤ (ε/2)*s^2+s^2*(ε/2) := by
      rw [abs_mul (s^2) (Q (F s) (G s)-Q F₀ G₀),abs_of_nonneg (sq_nonneg s)]
      exact add_le_add hW (mul_le_mul_of_nonneg_left hQ (sq_nonneg _))
    _ = _ := by ring

end TuranConvex
