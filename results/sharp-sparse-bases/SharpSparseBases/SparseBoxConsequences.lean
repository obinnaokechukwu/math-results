module
public import SharpSparseBases.CountingAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Source sparse-box normalization and weighted-to-unweighted consequences. -/
@[expose] public section
namespace SharpSparseBases
open Real Filter Topology
open scoped BigOperators
universe u

noncomputable def sparseU (h : ℕ) (N m : ℝ) : ℝ :=
  log (N^((h:ℝ)⁻¹)*log N/m)

noncomputable def sparseValue (h : ℕ) (N m : ℝ) : ℝ :=
  (h:ℝ)^2/(h-1:ℕ)*m*sparseU h N m/log N

theorem lowerJ_eq_h_sparseU {h : ℕ} (hh : 2≤h) {N m : ℝ}
    (hN : 1<N) (hm : 0<m) :
    lowerJ h N m 1=(h:ℝ)*sparseU h N m := by
  have hNp : 0<N := by linarith
  have hL : 0<log N := log_pos hN
  have hhn : (h:ℝ)≠0 := by positivity
  rw [lowerJ_log_identity h hN hm (by norm_num)]
  unfold sparseU
  rw [log_div (by positivity) hm.ne',log_mul (by positivity) hL.ne',log_rpow hNp]
  rw [log_one]
  field_simp [hhn]
  ring

theorem sparseValue_eq_lowerRawBudget {h : ℕ} (hh : 2≤h) {N m : ℝ}
    (hN : 1<N) (hm : 0<m) :
    sparseValue h N m=lowerRawBudget h 0 N m 1 := by
  unfold lowerRawBudget lowerCoeff sparseValue
  rw [lowerJ_eq_h_sparseU hh hN hm]
  ring

theorem sparseValue_atTop {h : ℕ} (hh : 2≤h) (N m : ℕ→ℝ)
    (H : LowerCountingRange h N m (fun _=>1)) :
    Tendsto (fun n => sparseValue h (N n) (m n)) atTop atTop := by
  apply (lowerRawBudget_atTop hh (ε:=0) (by norm_num) N m _ H.N_atTop H.m_pos H.P_pos H.P_small H.J_atTop H.J_small).congr'
  filter_upwards [H.N_atTop.eventually_gt_atTop 1,H.m_pos] with n hn hm
  exact (sparseValue_eq_lowerRawBudget hh hn hm).symm

/-- Fixed large side weights are sufficient, since the result is quantified
for every final error tolerance. This avoids any nonuniform choice of a
diverging sequence of weights. -/
theorem fixed_weight_range {h : ℕ} (_hh : 2≤h) (N m : ℕ→ℝ)
    (H : LowerCountingRange h N m (fun _=>1)) (W : ℝ) (hW : 1≤W) :
    LowerCountingRange h N m (fun _=>W^(h-1)) ∧
      Tendsto (fun n => lowerJ h (N n) (m n) (W^(h-1))/lowerJ h (N n) (m n) 1)
        atTop (𝓝 1) := by
  have hWp : 0<W := by linarith
  have hP : 0<W^(h-1) := pow_pos hWp _
  have hL := tendsto_log_atTop.comp H.N_atTop
  have hE : ∀ᶠ n in atTop,
      lowerJ h (N n) (m n) (W^(h-1))=lowerJ h (N n) (m n) 1+log (W^(h-1)) := by
    filter_upwards [H.N_atTop.eventually_gt_atTop 1,H.m_pos] with n hn hm
    rw [lowerJ_log_identity h hn hm hP,lowerJ_log_identity h hn hm (by norm_num),log_one]
    ring
  have hpSmall : Tendsto (fun n => log (W^(h-1))/log (N n)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=log (W^(h-1)))).mul hL.inv_tendsto_atTop
  have hJat : Tendsto (fun n => lowerJ h (N n) (m n) (W^(h-1))) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ H.J_atTop).congr' (hE.mono (fun n hn => hn.symm))
  have hJsmall : Tendsto (fun n => lowerJ h (N n) (m n) (W^(h-1))/log (N n)) atTop (𝓝 0) := by
    have ht := H.J_small.add hpSmall
    rw [zero_add] at ht
    apply ht.congr'
    filter_upwards [hE] with n hn
    rw [hn,add_div]
  refine ⟨⟨H.N_atTop,H.m_pos,Filter.Eventually.of_forall (fun _=>hP),hpSmall,hJat,hJsmall⟩,?_⟩
  have H' : Tendsto (fun n => log (W^(h-1))/lowerJ h (N n) (m n) 1) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=log (W^(h-1)))).mul H.J_atTop.inv_tendsto_atTop
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).add H'
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [hE,H.J_atTop.eventually_gt_atTop 0] with n hn hJ
  rw [hn,add_div,div_self hJ.ne']

/-- Weighted price divided by true unweighted scale tends to one for every
fixed positive side weight W. -/
theorem fixed_weight_price_ratio {h : ℕ} (hh : 2≤h) (N m : ℕ→ℝ)
    (H : LowerCountingRange h N m (fun _=>1)) (W : ℝ) (hW : 1≤W) :
    Tendsto (fun n => ((h:ℝ)/(h-1:ℕ)*m n*lowerJ h (N n) (m n) (W^(h-1))/log (N n))/
      sparseValue h (N n) (m n)) atTop (𝓝 1) := by
  apply ((fixed_weight_range hh N m H W hW).2).congr'
  filter_upwards [H.N_atTop.eventually_gt_atTop 1,H.m_pos,H.J_atTop.eventually_gt_atTop 0] with n hn hm hJ
  rw [sparseValue_eq_lowerRawBudget hh hn hm]
  unfold lowerRawBudget lowerCoeff
  have hL : 0<log (N n) := log_pos hn
  have hhn : (h:ℝ)≠0 := by positivity
  have hhd : ((h-1:ℕ):ℝ)≠0 := by exact_mod_cast (show h-1≠0 by omega)
  field_simp [hL.ne',hJ.ne',hm.ne',hhn,hhd]
  ring

/-- A true coordinate box and its row/non-row cost splitting. -/
def sideWeight (h : ℕ) (W : ℝ) (row : Fin h) : Fin h→ℝ :=
  fun i => if i=row then 1 else W

def otherCost {h : ℕ} {α : Fin h→Type u} (row : Fin h) (B : Box α) : ℕ :=
  ∑ i∈Finset.univ.erase row, (B i).card

theorem weighted_side_split {h : ℕ} {α : Fin h→Type u} (row : Fin h)
    (W : ℝ) (B : Box α) :
    weightedCost (sideWeight h W row) B=(B row).card+W*(otherCost row B) ∧
      unitCost B=(B row).card+otherCost row B := by
  classical
  have hr : row∈(Finset.univ : Finset (Fin h)) := Finset.mem_univ _
  constructor
  · unfold weightedCost sideWeight otherCost
    rw [←Finset.add_sum_erase _ _ hr]
    simp only [ite_true,one_mul,Nat.cast_sum,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [ite_eq_right (Finset.mem_erase.mp hi).1]
  · unfold unitCost otherCost
    rw [←Finset.add_sum_erase _ _ hr]

/-- A general exact eventual consequence of the weighted upper theorem,
with actual dependent coordinate alphabets and actual covers. -/
theorem sparse_from_weighted_boxes {h : ℕ} (hh : 2≤h)
    (N m : ℕ→ℝ) (H : LowerCountingRange h N m (fun _=>1))
    (α : ℕ→Fin h→Type u) (A : ℕ→Type u) [∀ n,DecidableEq (A n)]
    (T : ∀ n,Tuple (α n)→A n) (S : ∀ n,Finset (A n)) (row : Fin h)
    (weightedUpper : ∀ W : ℝ,1≤W → ∀ η : ℝ,0<η → ∀ᶠ n in atTop,
      ∃ B : Box (α n),Covers (T n) B (S n) ∧
        weightedCost (sideWeight h W row) B≤(1+η)*
          ((h:ℝ)/(h-1:ℕ)*m n*lowerJ h (N n) (m n) (W^(h-1))/log (N n))) :
    ∀ ε : ℝ,0<ε → ∀ᶠ n in atTop,
      ∃ B : Box (α n),Covers (T n) B (S n) ∧
        (unitCost B:ℝ)≤(1+ε)*sparseValue h (N n) (m n) ∧
        (otherCost row B:ℝ)≤ε*sparseValue h (N n) (m n) := by
  intro ε hε
  let η := min (ε/4) (1/4)
  have hη : 0<η := by unfold η; positivity
  have hηle : η≤ε/4 := min_le_left _ _
  have hη1 : η≤1/4 := min_le_right _ _
  let W := max 1 ((1+ε)/ε)
  have hW : 1≤W := le_max_left _ _
  have hWε : 1+ε≤ε*W := by
    have hh := (div_le_iff₀ hε).mp (le_max_right (1:ℝ) ((1+ε)/ε))
    nlinarith
  have hratio := fixed_weight_price_ratio hh N m H W hW
  have hV := sparseValue_atTop hh N m H
  filter_upwards [weightedUpper W hW η hη,hratio.eventually (gt_mem_nhds (show (1:ℝ)<1+η by linarith)),
    hV.eventually_gt_atTop 0] with n hb hn hv
  obtain ⟨B,hB,hc⟩ := hb
  let V := sparseValue h (N n) (m n)
  let Q := (h:ℝ)/(h-1:ℕ)*m n*lowerJ h (N n) (m n) (W^(h-1))/log (N n)
  have hQ : Q≤(1+η)*V := (div_le_iff₀ hv).mp hn.le
  have hcost : weightedCost (sideWeight h W row) B≤(1+ε)*V := by
    have he : (1+η)^2≤1+ε := by nlinarith [mul_nonneg hη.le (show 0≤1/4-η by linarith)]
    exact hc.trans ((mul_le_mul_of_nonneg_left hQ (by positivity)).trans (by
      rw [←mul_assoc,←pow_two]
      exact mul_le_mul_of_nonneg_right he hv.le))
  obtain ⟨hs,hu⟩ := weighted_side_split row W B
  have hOther : 0≤(otherCost row B:ℝ) := by positivity
  have hrow : 0≤((B row).card:ℝ) := by positivity
  refine ⟨B,hB,?_,?_⟩
  · rw [hu,Nat.cast_add]
    rw [hs] at hcost
    nlinarith [mul_le_mul_of_nonneg_right hW hOther]
  · rw [hs] at hcost
    have hWV : (1+ε)*V≤(ε*W)*V := mul_le_mul_of_nonneg_right hWε hv.le
    have hx : W*(otherCost row B:ℝ)≤W*(ε*V) := by linarith only [hcost,hWV,hrow]
    exact le_of_mul_le_mul_left hx (by linarith)

end SharpSparseBases
