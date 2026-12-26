module
public import SharpSparseBases.PrescribedSquareExample
public import SharpSparseBases.IntegerCritical

/-! The matching lower constant on the literal concrete square budgets. -/
@[expose] public section
open Filter Topology Real
open scoped BigOperators
namespace SharpSparseBases
open WeightedAsymptotic

theorem prescribed_square_floor_constant (a : ℝ) (ha : 1≤a) (N : ℕ→ℕ)
    (hN : Tendsto (fun n=>(N n:ℝ)) atTop atTop)
    {ε : ℝ} (he : ε<1) :
    Tendsto (fun n=>(prescribedRowBudget (d:=0) (N n) (criticalTargets 2 (N n))
      (fun _=>squareColumnCap a (N n)) ε:ℝ)/criticalIntegerScale (N n))
      atTop (𝓝 ((1-ε)*2*(1+a))) := by
  let X (n : ℕ) := prescribedRowRaw (d:=0) (N n) (criticalTargets 2 (N n))
    (fun _=>squareColumnCap a (N n)) ε
  let Q (n : ℕ) : ℝ := prescribedRowBudget (d:=0) (N n) (criticalTargets 2 (N n))
    (fun _=>squareColumnCap a (N n)) ε
  have H := (square_budget_range a ha (fun n=>(N n:ℝ)) hN).1
  have hX : LogScale (fun n=>(N n:ℝ)) X (1/2) := by
    have hconst : 0<(1-ε)*2 := by positivity
    have h := ((LogScale.const hN hconst).mul H.2.1).mul (budget_lambda_scale H)
    have hh := h.div (LogScale.log hN)
    simpa [X,prescribedRowRaw,mul_assoc] using hh
  have hXt := hX.to_atTop hN (by norm_num)
  have hQ : Tendsto (fun n=>Q n/X n) atTop (𝓝 1) := tendsto_nat_floor_div_atTop.comp hXt
  have hXratio : Tendsto (fun n=>X n/criticalIntegerScale (N n)) atTop (𝓝 ((1-ε)*2*(1+a))) := by
    have H := (square_budget_row_constant a ha (fun n=>(N n:ℝ)) hN).const_mul (1-ε)
    have h := show (1-ε)*(2*(1+a))=(1-ε)*2*(1+a) by ring
    rw [h] at H
    apply H.congr
    intro n
    unfold X prescribedRowRaw criticalIntegerScale
    norm_num
    ring
  have h := hQ.mul hXratio
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [hXt.eventually_gt_atTop 0] with n hn
  change Q n/X n*(X n/criticalIntegerScale (N n))=Q n/criticalIntegerScale (N n)
  exact div_mul_div_cancel₀ hn.ne'

/-- Actual typical lower at the literal floor cap and row threshold
(2(1+a)−δ)√N loglog N/log N; no assumption on the full table beyond
being a map, so this applies to every Latin square. -/
theorem prescribed_square_probability_tendsto_zero (a : ℝ) (ha : 1≤a)
    (N : ℕ→ℕ) (T : ∀ n,(Fin 2→Fin (N n))→Fin (N n))
    (hN : Tendsto (fun n=>(N n:ℝ)) atTop atTop) (δ : ℝ) (hδ : 0<δ) :
    Tendsto (fun n=>uniformProbability (Fin (N n)) (criticalTargets 2 (N n))
      (fun S=>∃ B : Box (fun _ : Fin 2=>Fin (N n)),
        ((B 0).card:ℝ)≤(2*(1+a)-δ)*criticalIntegerScale (N n) ∧
        (B 1).card≤squareColumnCap a (N n) ∧ Covers (T n) B S)) atTop (𝓝 0) := by
  let K := 2*(1+a)
  let ε := min (δ/(2*K)) (1/2)
  have hK : 0<K := by unfold K; linarith
  have he : 0<ε := lt_min (by positivity) (by norm_num)
  have he' : ε<1 := (min_le_right _ _).trans_lt (by norm_num)
  let m (n : ℕ) := criticalTargets 2 (N n)
  let t (_ : Fin 1) (n : ℕ) := squareColumnCap a (N n)
  have H := (square_budget_range a ha (fun n=>(N n:ℝ)) hN).1
  have hm : ∀ᶠ n in atTop,m n≤N n := by
    filter_upwards [criticalTargets_eventually_le (h:=2) (by decide) (fun n=>(N n:ℝ)) hN] with n hn
    exact_mod_cast hn
  have HP := prescribed_budget_probability_tendsto_zero (d:=0) N m t H he he' T hm
  have hQ := prescribed_square_floor_constant a ha N hN he'
  have htgt : K-δ<(1-ε)*2*(1+a) := by
    have hh := (le_div_iff₀ (show 0<2*K by positivity)).mp (min_le_left (δ/(2*K)) (1/2))
    unfold K at hh ⊢
    nlinarith
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds HP
  · filter_upwards [] with n
    unfold uniformProbability
    positivity
  · filter_upwards [hQ.eventually (lt_mem_nhds htgt),hN.eventually_gt_atTop 0,
      (tendsto_log_atTop.comp hN).eventually_gt_atTop 1] with n hn hNn hL
    have hl : 1<log (N n:ℝ) := hL
    have hr : 0<criticalIntegerScale (N n) := by
      unfold criticalIntegerScale
      exact div_pos (mul_pos (rpow_pos_of_pos hNn _) (log_pos hl)) (by linarith)
    have hq := (lt_div_iff₀ hr).mp hn
    apply subsetProbability_mono
    rintro S ⟨B,hB,hcol,hcov⟩
    refine ⟨B,?_,?_,hcov⟩
    · exact_mod_cast hB.trans hq.le
    · intro i
      have hi : i=0 := by apply Fin.ext; omega
      subst i
      exact hcol

theorem prescribed_square_exists_hard (a : ℝ) (ha : 1≤a)
    (N : ℕ→ℕ) (T : ∀ n,(Fin 2→Fin (N n))→Fin (N n))
    (hN : Tendsto (fun n=>(N n:ℝ)) atTop atTop) (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ n in atTop,∃ S : Finset (Fin (N n)),S.card=criticalTargets 2 (N n) ∧
      ¬∃ B : Box (fun _ : Fin 2=>Fin (N n)),
        ((B 0).card:ℝ)≤(2*(1+a)-δ)*criticalIntegerScale (N n) ∧
        (B 1).card≤squareColumnCap a (N n) ∧ Covers (T n) B S := by
  have HP := prescribed_square_probability_tendsto_zero a ha N T hN δ hδ
  filter_upwards [HP.eventually_lt_const (by norm_num : (0:ℝ)<1),
    criticalTargets_eventually_le (h:=2) (by decide) (fun n=>(N n:ℝ)) hN] with n hn hm
  exact exists_target_not_event (by simpa using hm) _ hn

end SharpSparseBases
