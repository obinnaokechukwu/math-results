module
public import TuranConvex.ManuscriptPwsComplexOrthogonalChartPhase
public import TuranConvex.ManuscriptPwsRegularizedPhaseLine

open scoped BigOperators

namespace TuranConvex

public theorem manuscript_pws_chart_inverse_insert_axis_analytic
    {d : ℕ} (b : OrthonormalBasis (Fin (d+1)) ℝ (EuclideanSpace ℝ (Fin (d+1))))
    (e : Fin (d+1)) (y : Fin d → ℝ) (s : ℂ) :
    AnalyticAt ℂ (fun u => manuscript_pws_complex_chart_inverse b
      (manuscript_pws_insert_axis e y u)) s := by
  let Z := manuscript_pws_insert_axis e y
  have hZ (j : Fin (d+1)) : AnalyticAt ℂ (fun u => Z u j) s := by
    rcases e.eq_self_or_eq_succAbove j with rfl | ⟨i, rfl⟩
    · have hId : AnalyticAt ℂ (fun u : ℂ => u) s := by
        rw [show (fun u : ℂ => u) = id from rfl]
        exact analyticAt_id
      simpa only [Z, manuscript_pws_insert_axis, Fin.insertNth_apply_same] using hId
    · simpa only [Z, manuscript_pws_insert_axis, Fin.insertNth_apply_succAbove] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (y i : ℂ)) s)
  have hsum (i : Fin (d+1)) (S : Finset (Fin (d+1))) :
      AnalyticAt ℂ (fun u => ∑ j ∈ S, Z u j * (b j i : ℂ)) s := by
    classical
    induction S using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) s)
    | insert j S hj ih =>
      have H : AnalyticAt ℂ (fun u => Z u j * (b j i : ℂ)) s := by
        simpa only [smul_eq_mul] using
          AnalyticAt.fun_smul (hZ j) (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (b j i : ℂ)) s)
      simpa only [Finset.sum_insert hj] using H.fun_add ih
  exact AnalyticAt.pi (fun i => hsum i Finset.univ)

end TuranConvex
