module
public import SharpSparseBases.WeightedFiniteGreedy
public import SharpSparseBases.CountingAsymptotics

@[expose] public section
open Filter Topology
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic

/-- Literal logarithmic exponent on the common ambient size. -/
def LogScale (N f:ℕ→ℝ) (a:ℝ) : Prop :=
  (∀ᶠ n in atTop,0<f n) ∧ Tendsto (fun n=>Real.log (f n)/Real.log (N n)) atTop (𝓝 a)

theorem LogScale.mul {N f g:ℕ→ℝ} {a b:ℝ} (hf:LogScale N f a) (hg:LogScale N g b) :
    LogScale N (fun n=>f n*g n) (a+b) := by
  refine ⟨?_,?_⟩
  · filter_upwards [hf.1,hg.1] with n hn hgn
    exact mul_pos hn hgn
  · apply (hf.2.add hg.2).congr'
    filter_upwards [hf.1,hg.1] with n hn hgn
    rw [Real.log_mul hn.ne' hgn.ne',add_div]

theorem LogScale.div {N f g:ℕ→ℝ} {a b:ℝ} (hf:LogScale N f a) (hg:LogScale N g b) :
    LogScale N (fun n=>f n/g n) (a-b) := by
  refine ⟨?_,?_⟩
  · filter_upwards [hf.1,hg.1] with n hn hgn
    exact div_pos hn hgn
  · apply (hf.2.sub hg.2).congr'
    filter_upwards [hf.1,hg.1] with n hn hgn
    rw [Real.log_div hn.ne' hgn.ne',sub_div]

theorem LogScale.pow {N f:ℕ→ℝ} {a:ℝ} (hf:LogScale N f a) (k:ℕ) :
    LogScale N (fun n=>f n^k) (k*a) := by
  refine ⟨?_,?_⟩
  · filter_upwards [hf.1] with n hn
    exact pow_pos hn _
  · apply (hf.2.const_mul (k:ℝ)).congr'
    filter_upwards [] with n
    rw [Real.log_pow,mul_div_assoc]

theorem LogScale.rpow {N f:ℕ→ℝ} {a:ℝ} (hf:LogScale N f a) (t:ℝ) :
    LogScale N (fun n=>f n^t) (t*a) := by
  refine ⟨?_,?_⟩
  · filter_upwards [hf.1] with n hn
    exact Real.rpow_pos_of_pos hn _
  · apply (hf.2.const_mul t).congr'
    filter_upwards [hf.1] with n hn
    rw [Real.log_rpow hn,mul_div_assoc]

theorem LogScale.const {N:ℕ→ℝ} (hN:Tendsto N atTop atTop) {c:ℝ} (hc:0<c) :
    LogScale N (fun _=>c) 0 := by
  refine ⟨Filter.Eventually.of_forall (fun _=>hc),?_⟩
  exact tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hN)

theorem LogScale.self {N:ℕ→ℝ} (hN:Tendsto N atTop atTop) :
    LogScale N N 1 := by
  refine ⟨hN.eventually_gt_atTop 0,?_⟩
  apply (tendsto_const_nhds (x:=1)).congr'
  filter_upwards [hN.eventually_gt_atTop 1] with n hn
  exact (div_self (Real.log_pos hn).ne').symm

theorem LogScale.log {N:ℕ→ℝ} (hN:Tendsto N atTop atTop) :
    LogScale N (fun n=>Real.log (N n)) 0 := by
  refine ⟨?_,?_⟩
  · filter_upwards [hN.eventually_gt_atTop 1] with n hn
    exact Real.log_pos hn
  · have h : Tendsto (fun x:ℝ=>Real.log x/x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h.comp (Real.tendsto_log_atTop.comp hN)

theorem LogScale.to_atTop {N f:ℕ→ℝ} {a:ℝ} (hN:Tendsto N atTop atTop)
    (hf:LogScale N f a) (ha:0<a) : Tendsto f atTop atTop := by
  have h := hf.2.pos_mul_atTop ha (Real.tendsto_log_atTop.comp hN)
  have h' : Tendsto (fun n=>Real.log (f n)) atTop atTop := by
    apply h.congr'
    filter_upwards [hN.eventually_gt_atTop 1] with n hn
    dsimp [Function.comp_def]; field_simp [(Real.log_pos hn).ne']
  apply (Real.tendsto_exp_atTop.comp h').congr'
  filter_upwards [hf.1] with n hn
  exact Real.exp_log hn

theorem LogScale.to_zero {N f:ℕ→ℝ} {a:ℝ} (hN:Tendsto N atTop atTop)
    (hf:LogScale N f a) (ha:a<0) : Tendsto f atTop (𝓝 0) := by
  have h := hf.2.neg_mul_atTop ha (Real.tendsto_log_atTop.comp hN)
  have h' : Tendsto (fun n=>Real.log (f n)) atTop atBot := by
    apply h.congr'
    filter_upwards [hN.eventually_gt_atTop 1] with n hn
    dsimp [Function.comp_def]; field_simp [(Real.log_pos hn).ne']
  apply (Real.tendsto_exp_atBot.comp h').congr'
  filter_upwards [hf.1] with n hn
  exact Real.exp_log hn

theorem LogScale.of_ratio_one {N f g:ℕ→ℝ} {a:ℝ} (hN:Tendsto N atTop atTop)
    (hf:LogScale N f a) (hg:∀ᶠ n in atTop,0<g n)
    (hr:Tendsto (fun n=>g n/f n) atTop (𝓝 1)) : LogScale N g a := by
  have hlog : Tendsto (fun n=>Real.log (g n/f n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((Real.continuousAt_log one_ne_zero).tendsto.comp hr)
  have hsmall : Tendsto (fun n=>Real.log (g n/f n)/Real.log (N n)) atTop (𝓝 0) :=
    hlog.div_atTop (Real.tendsto_log_atTop.comp hN)
  refine ⟨hg,?_⟩
  have h := hf.2.add hsmall
  apply (show Tendsto (fun n=>Real.log (f n)/Real.log (N n)+Real.log (g n/f n)/Real.log (N n))
      atTop (𝓝 a) by simpa using h).congr'
  filter_upwards [hf.1,hg] with n hfn hgn
  rw [Real.log_div hgn.ne' hfn.ne']
  ring

theorem LogScale.floor {N f:ℕ→ℝ} {a:ℝ} (hN:Tendsto N atTop atTop)
    (hf:LogScale N f a) (ha:0<a) :
    LogScale N (fun n=>(⌊f n⌋₊:ℝ)) a := by
  have ht := hf.to_atTop hN ha
  have hflo : Tendsto (fun n=>(⌊f n⌋₊:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp ht)
  exact LogScale.of_ratio_one hN hf (hflo.eventually_gt_atTop 0) (tendsto_nat_floor_div_atTop.comp ht)

theorem LogScale.squeeze {N f g h:ℕ→ℝ} {a:ℝ} (hN:Tendsto N atTop atTop)
    (hf:LogScale N f a) (hh:LogScale N h a)
    (hfg:∀ᶠ n in atTop,f n≤g n) (hgh:∀ᶠ n in atTop,g n≤h n) :
    LogScale N g a := by
  have hg : ∀ᶠ n in atTop,0<g n := by
    filter_upwards [hf.1,hfg] with n hfn hfg
    exact hfn.trans_le hfg
  refine ⟨hg,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hf.2 hh.2
  · filter_upwards [hf.1,hfg,hN.eventually_gt_atTop 1] with n hn hle hNn
    exact div_le_div_of_nonneg_right (Real.log_le_log hn hle) (Real.log_pos hNn).le
  · filter_upwards [hg,hgh,hN.eventually_gt_atTop 1] with n hn hle hNn
    exact div_le_div_of_nonneg_right (Real.log_le_log hn hle) (Real.log_pos hNn).le

theorem LogScale.prod {N:ℕ→ℝ} {ι:Type*} (hN:Tendsto N atTop atTop)
    (S:Finset ι) (f:ι→ℕ→ℝ) (a:ι→ℝ)
    (h:∀i∈S,LogScale N (f i) (a i)) :
    LogScale N (fun n=>∏ i∈S,f i n) (∑i∈S,a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using LogScale.const hN (by norm_num:0<(1:ℝ))
  | insert i S hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))

end SharpSparseBases.WeightedAsymptotic
