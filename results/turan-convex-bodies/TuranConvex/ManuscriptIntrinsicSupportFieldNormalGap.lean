module
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import TuranConvex.CompareShapeVariationPhysicalTangentChart
import TuranConvex.CompareShapeVariationChartPointwiseResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

public section
namespace TuranConvex

/-- Uniform global second-order normal gap of a genuine intrinsic C¹
field with Lipschitz tangent gradient. The close-normal estimate is
the exact tangent chart remainder; far normals use boundedness. -/
theorem manuscript_intrinsic_support_field_normal_gap
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (G : E → E) (B M L : ℝ)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hFval : ∀ x : E, ‖x‖ = 1 → |F x| ≤ B)
    (hGval : ∀ x : E, ‖x‖ = 1 → ‖G x‖ ≤ M)
    (hGtan : ∀ x : E, ‖x‖ = 1 → inner ℝ (G x) x = 0)
    (hF : ∀ x : E, ‖x‖ = 1 → HasFDerivAt
      (fun v : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
        F ((v : E) + Real.sqrt (1-‖(v : E)‖^2) • x))
      ((innerSL ℝ (G x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0)
    (hLip : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 →
      ‖G y-G x‖ ≤ L*‖y-x‖) :
    ∀ θ ω : E, ‖θ‖ = 1 → ‖ω‖ = 1 →
      |F ω - inner ℝ (F θ • θ+G θ) ω| ≤
        (17*B+20*M+4*L)*(1-inner ℝ θ ω) := by
  intro θ ω hθ hω
  let c := inner ℝ θ ω
  let a := ‖θ-ω‖
  have hcabs : |c| ≤ 1 := by
    simpa only [c,hθ,hω,mul_one] using abs_real_inner_le_norm θ ω
  have hc : c ≤ 1 := (le_abs_self c).trans hcabs
  have ha : 0 ≤ a := norm_nonneg _
  have haSq : a^2 = 2*(1-c) := by
    dsimp only [a,c]
    rw [norm_sub_sq_real,hθ,hω]
    ring
  have hinner : |inner ℝ (G θ) ω| ≤ M := by
    exact (abs_real_inner_le_norm (G θ) ω).trans (by rw [hω,mul_one]; exact hGval θ hθ)
  have hcoeff : 0 ≤ 17*B+20*M+4*L := by linarith
  rw [inner_add_left,real_inner_smul_left]
  change |F ω-(F θ*c+inner ℝ (G θ) ω)| ≤ _
  by_cases hnear : a ≤ 1/2
  · have hcs : 0 < c := by
      have hsq := (sq_le_sq₀ ha (by norm_num : (0:ℝ) ≤ 1/2)).mpr hnear
      nlinarith [haSq,hsq]
    let z := ω-c • θ
    have hchart := compareShapeVariation_positiveNormal_tangentChart θ ω hθ hω hcs
    change inner ℝ θ z = 0 ∧ ‖z‖ ≤ a ∧ ‖z‖^2 < 1 ∧
      Real.sqrt (1-‖z‖^2)=c ∧ ω=z+Real.sqrt (1-‖z‖^2) • θ at hchart
    have hres := compareShapeVariation_intrinsicChartPointwiseResidual
      F G θ z (2*L*‖z‖) M hθ hchart.1 (hchart.2.1.trans hnear)
      hGtan hF hGval (by
        intro x hx hd
        calc
          ‖G x-G θ‖ ≤ L*‖x-θ‖ := hLip θ x hθ hx
          _ ≤ L*(2*‖z‖) := mul_le_mul_of_nonneg_left hd hL
          _ = 2*L*‖z‖ := by ring)
    rw [← hchart.2.2.2.2] at hres
    have hzinner : inner ℝ (G θ) z = inner ℝ (G θ) ω := by
      dsimp only [z]
      rw [inner_sub_right,real_inner_smul_right,hGtan θ hθ,mul_zero,sub_zero]
    rw [hzinner] at hres
    have hzsq := (sq_le_sq₀ (norm_nonneg z) ha).mpr hchart.2.1
    have hres' : |F ω-F θ-inner ℝ (G θ) ω| ≤ (4*L+4*M)*(1-c) := by
      calc
        _ ≤ (2*L*‖z‖+2*M*‖z‖)*‖z‖ := hres
        _ = (2*L+2*M)*‖z‖^2 := by ring
        _ ≤ (2*L+2*M)*a^2 := mul_le_mul_of_nonneg_left hzsq (by linarith)
        _ = _ := by rw [haSq]; ring
    have hbnd : |F θ*(1-c)| ≤ B*(1-c) := by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hc)]
      exact mul_le_mul_of_nonneg_right (hFval θ hθ) (sub_nonneg.mpr hc)
    calc
      _ = |(F ω-F θ-inner ℝ (G θ) ω)+F θ*(1-c)| := by congr 1; ring
      _ ≤ |F ω-F θ-inner ℝ (G θ) ω|+|F θ*(1-c)| := abs_add_le _ _
      _ ≤ (4*L+4*M)*(1-c)+B*(1-c) := add_le_add hres' hbnd
      _ ≤ _ := by nlinarith [mul_nonneg hB (sub_nonneg.mpr hc),mul_nonneg hM (sub_nonneg.mpr hc)]
  · have hfar : 1/8 ≤ 1-c := by
      have hs : (1/2:ℝ) < a := lt_of_not_ge hnear
      have hh := (sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 1/2) ha).mpr hs
      nlinarith [haSq,hh]
    have hfc : |F θ*c| ≤ B := by
      rw [abs_mul]
      calc
        _ ≤ B*1 := mul_le_mul (hFval θ hθ) hcabs (abs_nonneg _) hB
        _ = _ := mul_one B
    calc
      _ ≤ |F ω|+|F θ*c+inner ℝ (G θ) ω| := by
        simpa only [sub_zero,zero_sub,abs_neg] using
          abs_sub_le (F ω) 0 (F θ*c+inner ℝ (G θ) ω)
      _ ≤ B+(|F θ*c|+|inner ℝ (G θ) ω|) :=
        add_le_add (hFval ω hω) (abs_add_le _ _)
      _ ≤ B+(B+M) := add_le_add le_rfl (add_le_add hfc hinner)
      _ ≤ _ := by
        have hfact : 0 ≤ 17*B+20*M+4*L := hcoeff
        have hm := mul_le_mul_of_nonneg_left hfar hfact
        linarith

end TuranConvex
