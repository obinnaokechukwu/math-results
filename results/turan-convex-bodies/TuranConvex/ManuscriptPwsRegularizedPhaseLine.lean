module
public import TuranConvex.ManuscriptPwsSincFourthProduct
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fin.Tuple.Basic

open scoped BigOperators

namespace TuranConvex

@[expose] public noncomputable def manuscript_pws_insert_axis
    {d : ℕ} (e : Fin (d+1)) (y : Fin d → ℝ) (s : ℂ) : Fin (d+1) → ℂ :=
  e.insertNth s (fun j => (y j : ℂ))

@[expose] public noncomputable def manuscript_pws_regularized_phase_line
    {d : ℕ} (A : (Fin (d+1) → ℂ) → ℂ) (e : Fin (d+1))
    (y : Fin d → ℝ) (w : Fin (d+1) → ℝ) (ε : ℝ) (s : ℂ) : ℂ :=
  let z := manuscript_pws_insert_axis e y s
  (A z * manuscript_sinc_fourth_product ε z) *
    Complex.exp ((∑ j, z j * (w j : ℂ)) * Complex.I)

public theorem manuscript_pws_regularized_phase_line_analytic
    {d : ℕ} (A : (Fin (d+1) → ℂ) → ℂ) (e : Fin (d+1))
    (y : Fin d → ℝ) (w : Fin (d+1) → ℝ) (ε : ℝ) (s : ℂ)
    (hA : AnalyticAt ℂ (fun u => A (manuscript_pws_insert_axis e y u)) s) :
    AnalyticAt ℂ (manuscript_pws_regularized_phase_line A e y w ε) s := by
  let Z := manuscript_pws_insert_axis e y
  have hZ (j : Fin (d+1)) : AnalyticAt ℂ (fun u => Z u j) s := by
    rcases e.eq_self_or_eq_succAbove j with rfl | ⟨i, rfl⟩
    · have hId : AnalyticAt ℂ (fun u : ℂ => u) s := by
        rw [show (fun u : ℂ => u) = id from rfl]
        exact analyticAt_id
      simpa only [Z, manuscript_pws_insert_axis, Fin.insertNth_apply_same] using hId
    · simpa only [Z, manuscript_pws_insert_axis, Fin.insertNth_apply_succAbove] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (y i : ℂ)) s)
  have hsum (S : Finset (Fin (d+1))) :
      AnalyticAt ℂ (fun u => ∑ j ∈ S, Z u j * (w j : ℂ)) s := by
    classical
    induction S using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) s)
    | insert i S hi ih =>
      have H : AnalyticAt ℂ (fun u => Z u i * (w i : ℂ)) s := by
        simpa only [smul_eq_mul] using
          AnalyticAt.fun_smul (hZ i) (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (w i : ℂ)) s)
      simpa only [Finset.sum_insert hi] using H.fun_add ih
  have hp : AnalyticAt ℂ (fun u => (∑ j, Z u j * (w j : ℂ)) * Complex.I) s := by
    simpa only [smul_eq_mul] using AnalyticAt.fun_smul (hsum Finset.univ)
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => Complex.I) s)
  have hexp : AnalyticAt ℂ (fun u => Complex.exp ((∑ j, Z u j * (w j : ℂ)) * Complex.I)) s :=
    analyticAt_cexp.comp hp
  have hr : AnalyticAt ℂ (fun u => manuscript_sinc_fourth_product ε (Z u)) s :=
    manuscript_sinc_fourth_product_line_analytic ε Z s hZ
  have hEq : manuscript_pws_regularized_phase_line A e y w ε =
      (fun u : ℂ => (A (Z u) * manuscript_sinc_fourth_product ε (Z u)) *
        Complex.exp ((∑ j, Z u j * (w j : ℂ)) * Complex.I)) := by
    funext u
    rfl
  rw [hEq]
  simpa only [Z, smul_eq_mul] using AnalyticAt.fun_smul (AnalyticAt.fun_smul hA hr) hexp

end TuranConvex
