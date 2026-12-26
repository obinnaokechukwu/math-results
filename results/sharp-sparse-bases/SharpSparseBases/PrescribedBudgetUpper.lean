module
public import SharpSparseBases.PrescribedBudgetScale
public import SharpSparseBases.WeightedSourceRange
import Mathlib.Tactic

/-! # Actual prescribed-capacity upper from the proved weighted theorem -/
@[expose] public section
open Filter Topology
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic
variable {d : ℕ}

noncomputable def budgetMaxIndex (N m : ℝ) (t : Fin (d+1)→ℝ) : Fin (d+1) :=
  (Finset.exists_max_image (Finset.univ : Finset (Fin (d+1))) (budgetWeight N m t) (by simp)).choose

theorem budgetMaxIndex_max (N m : ℝ) (t : Fin (d+1)→ℝ) (i : Fin (d+1)) :
    budgetWeight N m t i≤budgetWeight N m t (budgetMaxIndex N m t) :=
  (Finset.exists_max_image (Finset.univ : Finset (Fin (d+1))) (budgetWeight N m t) (by simp)).choose_spec.2 i (Finset.mem_univ _)

noncomputable def budgetParams (N m : ℕ→ℝ) (t : Fin (d+1)→ℕ→ℝ) : Parameters d :=
  ⟨N,m,m,fun n=>budgetWeight (N n) (m n) (fun i=>t i n) (budgetMaxIndex (N n) (m n) (fun i=>t i n)),
    fun _=>1,fun i n=>budgetWeight (N n) (m n) (fun j=>t j n) i,fun _=>0⟩

theorem budgetJ_ratio {N m : ℕ→ℝ} {t : Fin (d+1)→ℕ→ℝ} (H : BudgetRange N m t) :
    Tendsto (fun n=>(budgetParams N m t).J n/budgetLambda (N n) (m n) (fun i=>t i n)) atTop (𝓝 1) := by
  let lam := fun n=>budgetLambda (N n) (m n) (fun i=>t i n)
  have ht : Tendsto lam atTop atTop := H.2.2.2.1
  have hlog : Tendsto (fun x : ℝ=>Real.log x/x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have he := (hlog.comp ht).const_mul (2*(d+1:ℕ):ℝ)
  have he' := (tendsto_const_nhds (x:=(1:ℝ))).add he
  simp only [mul_zero,add_zero] at he'
  apply he'.congr'
  filter_upwards [H.1.eventually_gt_atTop 1,H.2.1.1,Filter.eventually_all.mpr H.2.2.1,ht.eventually_gt_atTop 0]
    with n hn hm hti hl
  have hJ : (budgetParams N m t).J n=lam n+2*(d+1:ℕ)*Real.log (lam n) :=
    budget_J_identity _ _ _ hn hm hti hl
  rw [hJ]
  change 1+2*(d+1:ℕ)*(Real.log (lam n)/lam n)=(lam n+2*(d+1:ℕ)*Real.log (lam n))/lam n
  field_simp [hl.ne']

theorem budgetJ_top {N m : ℕ→ℝ} {t : Fin (d+1)→ℕ→ℝ} (H : BudgetRange N m t) :
    Tendsto (budgetParams N m t).J atTop atTop := by
  have ht := (budgetJ_ratio H).pos_mul_atTop (by norm_num : 0<(1:ℝ)) H.2.2.2.1
  apply ht.congr'
  filter_upwards [H.2.2.2.1.eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ _ hn.ne'

theorem budgetJ_small {N m : ℕ→ℝ} {t : Fin (d+1)→ℕ→ℝ} (H : BudgetRange N m t) :
    Tendsto (fun n=>(budgetParams N m t).J n/(budgetParams N m t).L n) atTop (𝓝 0) := by
  have ht := (budgetJ_ratio H).mul H.2.2.2.2.1
  simp only [one_mul] at ht
  apply ht.congr'
  filter_upwards [H.2.2.2.1.eventually_gt_atTop 0,H.1.eventually_gt_atTop 1] with n hl hn
  unfold Parameters.L
  change _=(budgetParams N m t).J n/Real.log (N n)
  field_simp [hl.ne',(Real.log_pos hn).ne']

theorem budget_weighted_attained_max {N m : ℕ→ℝ} {t : Fin (d+1)→ℕ→ℝ} (H : BudgetRange N m t) :
    (∀ i,∀ᶠ n in atTop,1≤(budgetParams N m t).W i n ∧
      (budgetParams N m t).W i n≤(budgetParams N m t).Wmax n) ∧
    (∀ᶠ n in atTop,∃ i,(budgetParams N m t).Wmax n=(budgetParams N m t).W i n) := by
  refine ⟨?_,?_⟩
  · intro i
    filter_upwards [budget_weight_ge_one H] with n hn
    exact ⟨hn i,budgetMaxIndex_max _ _ _ i⟩
  · exact Filter.Eventually.of_forall fun n=>⟨budgetMaxIndex _ _ _,rfl⟩

/-- Actual prescribed list capacities and leading row count. This calls
the unconditional weighted existence theorem, not a hypothesized box. -/
theorem prescribed_budget_upper (N m R Q Δ : ℕ→ℝ) (t : Fin (d+1)→ℕ→ℝ)
    (H : BudgetRange N m t) (hΔ : ∀ᶠ n in atTop,1≤Δ n)
    (hΔsmall : Tendsto (fun n=>Real.log (Δ n)/budgetLambda (N n) (m n) (fun i=>t i n)) atTop (𝓝 0))
    (hR : LogScale N R 1) (hQ : LogScale N Q 0)
    (NN : ℕ→ℕ) (X C : ℕ→Type) (Z : ℕ→Fin d→Type)
    [∀ n,Fintype (X n)] [∀ n,DecidableEq (X n)]
    [∀ n,Fintype (C n)] [∀ n,DecidableEq (C n)]
    [∀ n i,Fintype (Z n i)] [∀ n i,DecidableEq (Z n i)] [∀ n i,Nonempty (Z n i)]
    (E : ∀ n,C n→Finset (GridCell (X n) (Fin (NN n)) (Z n)))
    (μ : ∀ n,C n→GridCell (X n) (Fin (NN n)) (Z n)→ℝ)
    (hN : ∀ n,(NN n:ℝ)=N n) (hm : ∀ n,(Fintype.card (C n):ℝ)=m n)
    (hRn : ∀ n,(Fintype.card (X n):ℝ)=R n)
    (hRN : ∀ᶠ n in atTop,(Fintype.card (X n):ℝ)≤N n)
    (hZ : ∀ᶠ n in atTop,∀ i,1/(Fintype.card (Z n i):ℝ)≤Q n/N n)
    (hμ : ∀ n c,RequestMass (E n c) (μ n c))
    (hcoll : ∀ᶠ n in atTop,∀ c i,collisionProbability
      (fun j=>gridDelete (X:=X n) (Y:=Fin (NN n)) (Z:=Z n) j) (E n c) (μ n c) i≤
      Δ n/((Fintype.card (X n):ℝ)*Fintype.card (GridTuple (Z n))))
    (η : ℝ) (hη : 0<η) :
    ∀ᶠ n in atTop,∃ B : GridBox (X n) (Fin (NN n)) (Z n), B.covers (E n) Finset.univ ∧
      (B.rows.card:ℝ)≤(1+η)*((d+2:ℕ):ℝ)/(d+1:ℕ)*m n*
        budgetLambda (N n) (m n) (fun i=>t i n)/Real.log (N n) ∧
      (∀ i : Fin d,(B.middle i).card≤t i.castSucc n) ∧ (B.last.card:ℝ)≤t (Fin.last d) n := by
  classical
  let P := budgetParams N m t
  let K : ℝ := (1+η/2)*((d+2:ℕ):ℝ)/(d+1:ℕ)
  let lam := fun n=>budgetLambda (N n) (m n) (fun i=>t i n)
  have hK : 0<K := by unfold K; positivity
  have hratio := budgetJ_ratio H
  have hΔJ : Tendsto (fun n=>Real.log (Δ n)/P.J n) atTop (𝓝 0) := by
    have ht := hΔsmall.div hratio (by norm_num)
    simp only [zero_div] at ht
    apply ht.congr'
    filter_upwards [H.2.2.2.1.eventually_gt_atTop 0,(budgetJ_top H).eventually_gt_atTop 0] with n hl hj
    change (Real.log (Δ n)/lam n)/(P.J n/lam n)=Real.log (Δ n)/P.J n
    change 0<lam n at hl
    change 0<P.J n at hj
    field_simp [hl.ne',hj.ne']
  obtain ⟨hW,hmax⟩ := budget_weighted_attained_max H
  have hcover := P.weighted_cover_upper_of_source R Q Δ H.1 H.2.1.1 hW
    (budget_weight_scale H) hmax (budgetJ_top H) (budgetJ_small H) hΔ hΔJ
    hR hQ NN X C Z E μ hN hm hRn hRN hZ hμ hcoll (η/2) (by positivity)
  have hsmall : 1<(1+η)/(1+η/2) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith
  have hcap : ∀ᶠ n in atTop,K*P.J n≤(lam n)^2 := by
    filter_upwards [hratio.eventually_lt_const (by norm_num : (1:ℝ)<2),
      H.2.2.2.1.eventually_ge_atTop (2*K+1),H.2.2.2.1.eventually_gt_atTop 0] with n hr hl hlp
    have hh := (div_lt_iff₀ hlp).mp hr
    nlinarith only [mul_le_mul_of_nonneg_left hh.le hK.le,mul_le_mul_of_nonneg_right (show 2*K≤lam n by linarith) hlp.le]
  filter_upwards [hcover,hcap,hratio.eventually_lt_const hsmall,H.1.eventually_gt_atTop 1,H.2.1.1,
    Filter.eventually_all.mpr H.2.2.1,H.2.2.2.1.eventually_gt_atTop 0] with n hB hcap hr hn hmn ht hlp
  obtain ⟨B,hB,hcost⟩ := hB
  have hweights (i : Fin (d+1)) : 0<budgetWeight (N n) (m n) (fun i=>t i n) i := by
    unfold budgetWeight
    exact div_pos (mul_pos hmn (sq_pos_of_pos hlp)) (mul_pos (Real.log_pos hn) (ht i))
  let sizes (i : Fin (d+1)) : ℝ := Fin.lastCases (B.last.card:ℝ) (fun j=>(B.middle j).card) i
  have hcost' : (B.rows.card:ℝ)+∑ i,budgetWeight (N n) (m n) (fun i=>t i n) i*sizes i≤K*m n*P.J n/Real.log (N n) := by
    rw [Fin.sum_univ_castSucc]
    simpa [P,budgetParams,Parameters.L,GridBox.cost,K,sizes,add_assoc] using hcost
  have hsizes (i : Fin (d+1)) : 0≤sizes i := by
    refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [sizes]
  have hsum : 0≤∑ i,budgetWeight (N n) (m n) (fun i=>t i n) i*sizes i :=
    Finset.sum_nonneg (fun i _=>mul_nonneg (hweights i).le (hsizes i))
  have hcaps := budget_capacity_of_weighted_cost (N n) (m n) (P.J n) K (fun i=>t i n) hn hmn ht hlp
    hsizes (by linarith [show 0≤(B.rows.card:ℝ) by positivity]) hcap
  refine ⟨B,hB,?_,?_,?_⟩
  · have hr' := (div_lt_iff₀ hlp).mp hr
    have hh : K*P.J n≤(1+η)*((d+2:ℕ):ℝ)/(d+1:ℕ)*lam n := by
      have h := mul_le_mul_of_nonneg_left hr'.le hK.le
      unfold K at h
      have heq : (1+η/2)*((d+2:ℕ):ℝ)/(d+1:ℕ)*((1+η)/(1+η/2)*lam n)=
          (1+η)*((d+2:ℕ):ℝ)/(d+1:ℕ)*lam n := by field_simp
      rw [heq] at h
      exact h
    calc
      _ ≤ K*m n*P.J n/Real.log (N n) := by linarith
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (Real.log_pos hn).le
        nlinarith only [mul_le_mul_of_nonneg_left hh hmn.le]
  · intro i
    simpa [sizes] using hcaps i.castSucc
  · simpa [sizes] using hcaps (Fin.last d)

end SharpSparseBases.WeightedAsymptotic
