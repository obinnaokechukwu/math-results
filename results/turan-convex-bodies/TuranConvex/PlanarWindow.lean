module
public import TuranConvex.Interface
import all TuranConvex.Interface
public import TuranConvex.PlanarAssembly
public import TuranConvex.PlanarSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public section
namespace TuranConvex
private theorem planarCosineModel_abs (s t : ℝ) : |planarCosineModel s t| ≤ 32/5 := by
  apply abs_le.mpr
  unfold planarCosineModel
  have c (x : ℝ) := abs_le.mp (Real.abs_cos_le_one x)
  constructor <;> linarith [(c t).1,(c t).2,(c (s/4+11*t/16)).1,(c (s/4+11*t/16)).2,
    (c (-s/4+11*t/16)).1,(c (-s/4+11*t/16)).2,(c (s/2)).1,(c (s/2)).2]

private theorem window_ratio_bounds (R L v : ℝ) (hR : 0≤R) (hL : 1≤L)
    (hLR : 2*R ≤ L) (hv : |v| ≤ R) :
    0 ≤ L^2/(L+v)^2 ∧ L^2/(L+v)^2 ≤ 4 ∧
    |L^2/(L+v)^2-1| ≤ (8*R+4*R^2)/L := by
  have hLo : 0<L := by linarith
  have hti : L/2 ≤ L+v := by linarith [(abs_le.mp hv).1]
  have ht : 0<L+v := by linarith
  have hs2 : (L/2)^2 ≤ (L+v)^2 := by
    gcongr
  refine ⟨by positivity, (div_le_iff₀ (sq_pos_of_pos ht)).2 (by linarith), ?_⟩
  have rat : L^2/(L+v)^2-1 = -(v*(2*L+v))/(L+v)^2 := by
    field_simp
    ring
  rw [rat,abs_div,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg (L+v)),abs_of_pos (by linarith : 0<2*L+v)]
  have hn : |v| * (2*L+v) ≤ R*(2*L+R) := by
    exact mul_le_mul hv (by linarith [(abs_le.mp hv).2]) (by linarith) hR
  calc
    _ ≤ R*(2*L+R)/(L/2)^2 := by
      gcongr
    _ = (8*R*L+4*R^2)/L^2 := by field_simp; ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hLo) hLo).2
      have hL2 : L ≤ L^2 := by nlinarith [mul_nonneg hLo.le (sub_nonneg.mpr hL)]
      nlinarith [mul_le_mul_of_nonneg_left hL2 (sq_nonneg R)]

/-- An explicit bounded-window error after changing the scale from (Λ+v)² to Λ². -/
theorem planarWindow_profile_error (R L s v : ℝ) (hR : 0 ≤ R) (hL : 1 ≤ L)
    (hLR : 2*R ≤ L) (hs : |s| ≤ R) (hv : |v| ≤ R) :
    ‖((L^2 / (L+v)^2 : ℝ) : ℂ) * planarVerticalProfile s (L+v) -
        (planarCosineModel s (L+v) : ℂ)‖ ≤
      (16*(R^2+14*R+28)+(32/5)*(8*R+4*R^2))/L := by
  let T := L+v
  let q := L^2/T^2
  let I := planarVerticalProfile s T
  let M := planarCosineModel s T
  let K := R^2+14*R+28
  have hLo : 0<L := by linarith
  have ht2 : L/2≤T := by dsimp [T]; linarith [(abs_le.mp hv).1]
  have ht : 0<T := by linarith
  obtain ⟨hq0,hq4,hq1⟩ := window_ratio_bounds R L v hR hL hLR hv
  change 0≤q at hq0
  change q≤4 at hq4
  change |q-1|≤_ at hq1
  have hK : 0≤K := by dsimp [K]; positivity
  have hsLeft : 0 ≤ R+s := by linarith [(abs_le.mp hs).1]
  have hsq : s^2≤R^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr (abs_le.mp hs).2) hsLeft]
  have hI : ‖I - (M : ℂ)‖ ≤ 2*K/T :=
    (planarVerticalProfile_error_le s T ht).trans (by
      apply div_le_div_of_nonneg_right _ ht.le
      dsimp [K]
      linarith)
  have hErr : q*‖I-(M : ℂ)‖ ≤ 16*K/L := by
    calc
      _ ≤ 4*(2*K/(L/2)) := by
        apply mul_le_mul hq4 _ (norm_nonneg _) (by norm_num)
        exact hI.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ht2)
      _ = _ := by field_simp; ring
  have he : (q : ℂ)*I - M = (q : ℂ)*(I-M) + (((q-1 : ℝ) : ℂ)*M) := by push_cast; ring
  change ‖(q : ℂ)*I-M‖ ≤ _
  rw [he]
  calc
    _ ≤ ‖(q : ℂ)*(I-M)‖ + ‖((q-1 : ℝ) : ℂ)*M‖ := norm_add_le _ _
    _ = q*‖I-(M : ℂ)‖ + |q-1| * |M| := by
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq0]
    _ ≤ 16*K/L + ((8*R+4*R^2)/L)*(32/5) :=
      add_le_add hErr (mul_le_mul hq1 (planarCosineModel_abs s T) (abs_nonneg _) (by positivity))
    _ = _ := by dsimp [K]; ring
end TuranConvex
namespace TuranConvex
/-- The bounded-window α=2 asymptotic, now for the actual Euclidean indicator transform. -/
theorem planarStarFourier_uniform_window (R eps : ℝ) (hR : 0 ≤ R) (heps : 0 < eps) :
    ∃ L0 : ℝ, 0 < L0 ∧ ∀ L s v : ℝ, L0 ≤ L → |s| ≤ R → |v| ≤ R →
      ‖(L : ℂ)^2 * planarStarFourier s (L+v) - (planarCosineModel s (L+v) : ℂ)‖ < eps := by
  let C := 16*(R^2+14*R+28)+(32/5)*(8*R+4*R^2)
  let L0 := max 1 (max (2*R) (C/eps+1))
  have h1 : 1≤L0 := le_max_left _ _
  have h2 : 2*R≤L0 := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : C/eps+1≤L0 := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L0, by linarith, ?_⟩
  intro L s v hL hs hv
  have ht : 0 < L+v := by linarith [(abs_le.mp hv).1]
  have hLo : 0 < L := by linarith
  have hC : C/eps<L := by linarith
  have hCe : C/L<eps := (div_lt_iff₀ hLo).2 (by linarith [(div_lt_iff₀ heps).1 hC])
  have h := planarWindow_profile_error R L s v hR (h1.trans hL) (h2.trans hL) hs hv
  have htrue : ((L^2/(L+v)^2 : ℝ) : ℂ) * planarVerticalProfile s (L+v) =
      (L : ℂ)^2 * planarStarFourier s (L+v) := by
    rw [← planar_slice_fubini s (L+v) ht.ne']
    have hNZ : ((L+v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast at hNZ ⊢
    field_simp
  rw [htrue] at h
  exact h.trans_lt hCe

end TuranConvex
namespace TuranConvex
/-- The explicit planar Fourier-model error bound for the actual Euclidean indicator. -/
theorem planarStarFourier_planarmodel (s t : ℝ) (ht : 0 < t) :
    ‖(t : ℂ)^2 * planarStarFourier s t - (planarCosineModel s t : ℂ)‖ ≤
      2*(s^2+14*|s|+28)/t := by
  rw [planar_slice_fubini s t ht.ne']
  exact planarVerticalProfile_error_le s t ht
end TuranConvex
