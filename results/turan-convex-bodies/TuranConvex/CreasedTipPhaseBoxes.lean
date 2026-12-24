module

public import TuranConvex.CreasedTipCoefficient
import all TuranConvex.CreasedTipGraphs
import all TuranConvex.CreasedSections
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Uniform physical slope boxes and exact horizontal Pi Haar coordinates -/

public section
open Filter MeasureTheory
open scoped BigOperators ContDiff Pointwise RealInnerProductSpace Topology

namespace TuranConvex

/-- One actual box for all physical upper-tip sign branches, with nonzero
coordinate derivatives throughout a larger concentric box. Derivative signs
may differ across coordinate and sector. -/
theorem exists_crease_tip_uniform_partial_box {d : ℕ} (hd : 2 ≤ d)
    (Φ : Ambient d → ℝ) (b : OrthonormalBasis (Fin d) ℝ (Ambient d))
    (v h : Fin d) (κ a : ℝ) (K : SymmetricBody d) (zLower zUpper : Fin 3 → ℝ)
    (hs : CreasedSixTipSections Φ b v h κ a K zLower zUpper)
    (r δ : ℝ) (g : Fin 3 → CreaseSignPattern v → CreaseHorizontal v → ℝ)
    (hg : CreasedUpperTipGraphs Φ b v h κ a K zUpper r δ g) :
    ∃ (B ρ c : ℝ), 0 < ρ ∧ ρ < B / 2 ∧ ρ < δ ∧ 0 < c ∧
      ∀ i σ (q : CreaseHorizontal v),
        (∀ j : CreaseHorizontalIndex v, |q j| ≤ 2 * B) →
        q ∈ Metric.ball (0 : CreaseHorizontal v) r ∧
        ∀ j : CreaseHorizontalIndex v,
          c ≤ |(fderiv ℝ (g i σ) q) (EuclideanSpace.single j (1 : ℝ))| := by
  classical
  let J := CreaseHorizontalIndex v
  let I := Fin 3 × (CreaseSignPattern v × J)
  let f (α : I) (q : CreaseHorizontal v) :=
    |(fderiv ℝ (g α.1 α.2.1) q) (EuclideanSpace.single α.2.2 (1 : ℝ))|
  have hfz (α : I) : 0 < f α 0 := by
    apply abs_pos.mpr
    exact creaseUpperTipGraphDeriv_ne_zero Φ b v h κ a K zLower zUpper hs r δ g hg
      α.1 α.2.1 α.2.2
  have hdi : Nonempty J := by
    let i₀ : Fin d := ⟨0,by omega⟩
    let i₁ : Fin d := ⟨1,by omega⟩
    by_cases he : i₀ = v
    · refine ⟨⟨i₁,fun hh ↦ ?_⟩⟩
      have hn : i₁ ≠ i₀ := fun heq ↦ Nat.one_ne_zero (congrArg Fin.val heq)
      exact hn (hh.trans he.symm)
    · exact ⟨⟨i₀,he⟩⟩
  let j₀ : J := Classical.choice hdi
  let D : Finset ℝ := Finset.univ.image (fun α : I ↦ f α 0)
  have hD : D.Nonempty := ⟨f (0,((fun _ ↦ true),j₀)) 0,
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let μ := D.min' hD
  have hμ : 0 < μ := by
    obtain ⟨α,_,hα⟩ := Finset.mem_image.mp (Finset.min'_mem D hD)
    change f α 0 = μ at hα
    exact hα ▸ hfz α
  have hμF (α : I) : μ ≤ f α 0 :=
    Finset.min'_le D _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))
  let c := μ/2
  have hc : 0 < c := div_pos hμ (by norm_num)
  have hcsmall (α : I) : c < f α 0 := (half_lt_self hμ).trans_le (hμF α)
  have hfCont (α : I) : ContinuousAt (f α) 0 := by
    have hAt := (hg.smooth α.1 α.2.1 0 (Metric.mem_ball_self hg.baseRadius_pos)).contDiffAt
      (Metric.ball_mem_nhds _ hg.baseRadius_pos)
    have hDAt : ContinuousAt (fderiv ℝ (g α.1 α.2.1)) 0 :=
      (hAt.fderiv_right (m := 0) (by simp)).continuousAt
    exact (hDAt.clm_apply continuousAt_const).abs
  have hOne (α : I) : ∀ᶠ q in 𝓝 (0 : CreaseHorizontal v), c ≤ f α q := by
    have he : ∀ᶠ q in 𝓝 (0 : CreaseHorizontal v), c < f α q :=
      (hfCont α).eventually (Ioi_mem_nhds (hcsmall α))
    exact he.mono fun _ hq ↦ hq.le
  let Q : Set (CreaseHorizontal v) := {q | q ∈ Metric.ball 0 r ∧ ∀ α : I, c ≤ f α q}
  have hBall : ∀ᶠ q in 𝓝 (0 : CreaseHorizontal v), q ∈ Metric.ball 0 r :=
    Metric.ball_mem_nhds _ hg.baseRadius_pos
  have hQnh : Q ∈ 𝓝 (0 : CreaseHorizontal v) :=
    hBall.and (Filter.eventually_all.mpr hOne)
  obtain ⟨r₀,hr₀,hrQ⟩ := Metric.mem_nhds_iff.mp hQnh
  let B : ℝ := r₀ / (4 * ((d : ℝ)+1))
  have hden : 0 < 4 * ((d : ℝ)+1) := by positivity
  have hB : 0 < B := div_pos hr₀ hden
  let ρ := min (B/4) (δ/2)
  have hρ : 0 < ρ := lt_min (div_pos hB (by norm_num)) (div_pos hg.heightRadius_pos (by norm_num))
  have hρB : ρ < B/2 := (min_le_left _ _).trans_lt (by linarith)
  have hρδ : ρ < δ := (min_le_right _ _).trans_lt (half_lt_self hg.heightRadius_pos)
  have hcard : Fintype.card J ≤ d := by
    simpa using Fintype.card_le_of_injective (fun j : J ↦ j.1) Subtype.val_injective
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hcastCard : (Fintype.card J : ℝ) ≤ d := by exact_mod_cast hcard
  have hcap : (d : ℝ)*(2*B) ≤ r₀ / 2 := by
    have hBeq : (4 * ((d:ℝ)+1)) * B = r₀ := by
      exact mul_div_cancel₀ _ hden.ne'
    nlinarith only [hBeq,hB]
  refine ⟨B,ρ,c,hρ,hρB,hρδ,hc,?_⟩
  intro i σ q hq
  have hS : (∑ j : J, ‖q j‖^2) ≤ (d : ℝ) * (2*B)^2 := by
    calc
      _ ≤ ∑ _j : J, (2*B)^2 := Finset.sum_le_sum fun j _ ↦ by
        rw [Real.norm_eq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hq j)
      _ = (Fintype.card J : ℝ)*(2*B)^2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcastCard (sq_nonneg _)
  have hNorm : ‖q‖ ≤ (d:ℝ)*(2*B) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : J ↦ ℝ)]
    refine hS.trans ?_
    calc
      _ ≤ (d:ℝ)^2*(2*B)^2 :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hd1,sq_nonneg ((d:ℝ)-1)]) (sq_nonneg _)
      _ = _ := by ring
  have hqR : q ∈ Metric.ball (0 : CreaseHorizontal v) r₀ := by
    rw [Metric.mem_ball,dist_zero_right]
    exact (hNorm.trans hcap).trans_lt (half_lt_self hr₀)
  have hres : q ∈ Q := hrQ hqR
  exact ⟨hres.1,fun j ↦ hres.2 (i,(σ,j))⟩

/-- Transport the Euclidean horizontal chart to the Pi-coordinate box
used in the endpoint integral. The actual canonical volumes agree and
the coordinate unit vector receives no extra scale. -/
theorem crease_tip_horizontal_pi_volume_partial {d : ℕ} (v : Fin d)
    (G : CreaseHorizontal v → ℝ) (q : CreaseHorizontalIndex v → ℝ)
    (hG : DifferentiableAt ℝ G (WithLp.toLp 2 q))
    (j : CreaseHorizontalIndex v) :
    let P : (CreaseHorizontalIndex v → ℝ) ≃L[ℝ] CreaseHorizontal v :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : CreaseHorizontalIndex v ↦ ℝ)).symm
    MeasurePreserving P volume volume ∧
      deriv (fun t : ℝ ↦ G (P (Function.update q j t))) (q j) =
        (fderiv ℝ G (P q)) (EuclideanSpace.single j (1 : ℝ)) := by
  classical
  let P : (CreaseHorizontalIndex v → ℝ) ≃L[ℝ] CreaseHorizontal v :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : CreaseHorizontalIndex v ↦ ℝ)).symm
  let e := EuclideanSpace.single j (1 : ℝ)
  let line (t : ℝ) := P q + (t-q j) • e
  have hline (t : ℝ) : P (Function.update q j t) = line t := by
    ext i
    change Function.update q j t i = q i + (t-q j) * (EuclideanSpace.single j (1 : ℝ)) i
    rw [PiLp.single_apply]
    by_cases h : i = j
    · subst i
      simp
    · simp [h]
  have hdline : HasDerivAt line e (q j) := by
    have hA : HasDerivAt (fun t : ℝ ↦ (t-q j) • e) e (q j) := by
      simpa only [one_smul] using (((hasDerivAt_id' (q j)).sub_const (q j)).smul_const e)
    exact hA.const_add (P q)
  have hb : P q = line (q j) := by simp [line]
  have hdG : HasFDerivAt G (fderiv ℝ G (P q)) (P q) := hG.hasFDerivAt
  have hcomp := (hdG.comp_hasDerivAt_of_eq (q j) hdline hb).deriv
  refine ⟨PiLp.volume_preserving_toLp _,?_⟩
  change deriv (fun t ↦ G (P (Function.update q j t))) (q j) = _
  simp_rw [hline]
  exact hcomp

end TuranConvex
