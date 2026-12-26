module
public import SharpSparseBases.SparseOptimalCosts

/-! # Actual worst/typical asymptotic squeeze from finite upper and lower bounds. -/
@[expose] public section
namespace SharpSparseBases
open Real Filter Topology
open scoped BigOperators Pointwise
universe u

theorem sparseBudget_eq_floor {h : ℕ} (hh : 2≤h) {N m ε : ℝ}
    (hN : 1<N) (hm : 0<m) :
    lowerBudget h ε N m 1=⌊(1-ε)*sparseValue h N m⌋₊ := by
  unfold lowerBudget lowerRawBudget lowerCoeff sparseValue
  rw [lowerJ_eq_h_sparseU hh hN hm]
  congr 1
  ring

/-- Generic exact full-table lower event for arbitrary varying finite alphabet,
not just Fin n. No Latin assumption on the table is used. -/
theorem generic_box_lower_probability {h : ℕ} (hh : 2≤h) {ε : ℝ}
    (he0 : 0<ε) (he1 : ε<1)
    (G : ℕ→Type u) [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)] [∀ n,Nonempty (G n)]
    (m : ℕ→ℕ) (T : ∀ n,(Fin h→G n)→G n)
    (hm : ∀ᶠ n in atTop,m n≤Fintype.card (G n))
    (H : LowerCountingRange h (fun n=>(Fintype.card (G n):ℝ)) (fun n=>(m n:ℝ)) (fun _=>1)) :
    Tendsto (fun n=>uniformProbability (G n) (m n)
      (fun S=>∃ B : Box (fun _ : Fin h=>G n),
        unitCost B≤lowerBudget h ε (Fintype.card (G n)) (m n) 1 ∧ Covers (T n) B S)) atTop (𝓝 0) := by
  have hB := lower_count_bound_tendsto_zero hh he0 he1 _ _ _ H
  have hq := lowerBudget_le_N_eventually hh he1 _ _ _ H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
  · filter_upwards [] with n
    unfold uniformProbability
    positivity
  · filter_upwards [hm,hq] with n hmn hqn
    let N := Fintype.card (G n)
    let q := lowerBudget h ε N (m n) 1
    have hqN : q≤N := by exact_mod_cast hqn
    have hq' : q≤h*N := hqN.trans (Nat.le_mul_of_pos_left _ (by omega))
    simpa [weightedCost,unitCost,lowerBoundExpression,Real.rpow_natCast,N,q,←Nat.cast_sum] using
      weighted_box_probability_bound (T n) N rfl (fun _=>rfl) (fun _ : Fin h=>(1:ℝ))
        (fun _=>le_rfl) (m n) q hmn hq'

theorem generic_common_lower_probability {h : ℕ} (hh : 2≤h) {ε : ℝ}
    (he0 : 0<ε) (he1 : ε<1)
    (G : ℕ→Type u) [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)] [∀ n,Nonempty (G n)]
    (m : ℕ→ℕ) (T : ∀ n,(Fin h→G n)→G n)
    (hm : ∀ᶠ n in atTop,m n≤Fintype.card (G n))
    (H : LowerCountingRange h (fun n=>(Fintype.card (G n):ℝ)) (fun n=>(m n:ℝ)) (fun _=>1)) :
    Tendsto (fun n=>uniformProbability (G n) (m n)
      (fun S=>∃ B : Finset (G n), B.card≤lowerBudget h ε (Fintype.card (G n)) (m n) 1 ∧ Covers (T n) (commonBox B) S)) atTop (𝓝 0) := by
  have hB := lower_count_bound_tendsto_zero hh he0 he1 _ _ _ H
  have hq := lowerBudget_le_N_eventually hh he1 _ _ _ H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
  · filter_upwards [] with n
    unfold uniformProbability
    positivity
  · filter_upwards [hm,hq] with n hmn hqn
    let N := Fintype.card (G n)
    let q := lowerBudget h ε N (m n) 1
    have hqN : q≤N := by exact_mod_cast hqn
    simpa [lowerBoundExpression,Real.rpow_natCast,N,q] using
      common_list_probability_bound (T n) (by omega : 1≤h) N rfl (m n) q hmn hqN

/-- Abstract finite optimum squeeze. The lower hypothesis is the genuine
uniform event on m-subsets, not an assumed worst-case lower bound. -/
theorem worst_and_typical_of_bounds (G : ℕ→Type u) [∀ n,Fintype (G n)]
    (m : ℕ→ℕ) (V : ℕ→ℝ) (cost : ∀ n,Finset (G n)→ℕ)
    (hm : ∀ᶠ n in atTop,m n≤Fintype.card (G n))
    (hV : ∀ᶠ n in atTop,0<V n)
    (hup : ∀ ε : ℝ,0<ε→∀ᶠ n in atTop,∀ S : Finset (G n), S.card=m n→
      (cost n S:ℝ)≤(1+ε)*V n)
    (hlo : ∀ ε : ℝ,0<ε→ε<1→Tendsto (fun n=>uniformProbability (G n) (m n)
      (fun S=>(cost n S:ℝ)≤(1-ε)*V n)) atTop (𝓝 0)) :
    Tendsto (fun n=>(worstCosts (m n) (cost n):ℝ)/V n) atTop (𝓝 1) ∧
      ∀ ε : ℝ,0<ε→Tendsto (fun n=>uniformProbability (G n) (m n)
        (fun S=>1-ε≤(cost n S:ℝ)/V n ∧ (cost n S:ℝ)/V n≤1+ε)) atTop (𝓝 1) := by
  classical
  constructor
  · apply tendsto_order.2
    constructor
    · intro a ha
      let ε := min ((1-a)/2) (1/2)
      have he : 0<ε := by unfold ε; positivity
      have he1 : ε<1 := (min_le_right _ _).trans_lt (by norm_num)
      have hae : a<1-ε := by have := min_le_left ((1-a)/2) (1/2); unfold ε; linarith
      have hp := (hlo ε he he1).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
      filter_upwards [hp,hm,hV] with n hn hmn hv
      obtain ⟨S,hS,hbad⟩ := exists_target_not_event hmn (fun S=>(cost n S:ℝ)≤(1-ε)*V n) hn
      have hcost : (1-ε)*V n<(cost n S:ℝ) := lt_of_not_ge hbad
      have hW : (cost n S:ℝ)≤worstCosts (m n) (cost n) := by exact_mod_cast le_worstCosts (m n) (cost n) S hS
      exact hae.trans ((lt_div_iff₀ hv).mpr (hcost.trans_le hW))
    · intro a ha
      let ε := (a-1)/2
      have he : 0<ε := by unfold ε; linarith
      filter_upwards [hup ε he,hV] with n hn hv
      have hq : worstCosts (m n) (cost n)≤⌊(1+ε)*V n⌋₊ := by
        apply worstCosts_le
        intro S hS
        exact (Nat.le_floor_iff (by positivity : 0≤(1+ε)*V n)).mpr (hn S hS)
      have hW : (worstCosts (m n) (cost n):ℝ)≤(1+ε)*V n :=
        (by exact_mod_cast hq : (worstCosts (m n) (cost n):ℝ)≤(⌊(1+ε)*V n⌋₊:ℕ)).trans
          (Nat.floor_le (by positivity))
      exact ((div_le_iff₀ hv).mpr hW).trans_lt (by unfold ε;linarith)
  · intro ε he
    let η := min ε (1/2)
    have hη : 0<η := by unfold η;positivity
    have hη1 : η<1 := (min_le_right _ _).trans_lt (by norm_num)
    have hηε : η≤ε := min_le_left _ _
    have hc : Tendsto (fun n=>1-uniformProbability (G n) (m n)
        (fun S=>(cost n S:ℝ)≤(1-η)*V n)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (hlo η hη hη1)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hc tendsto_const_nhds
    · filter_upwards [hm,hV,hup ε he] with n hn hv hu
      rw [←uniformProbability_compl_event (m n) hn]
      apply uniformProbability_mono_on_mSubsets
      intro S hs hbad
      have hgood : (1-η)*V n<(cost n S:ℝ) := lt_of_not_ge hbad
      exact ⟨(by linarith : 1-ε≤1-η).trans ((lt_div_iff₀ hv).mpr hgood).le,
        (div_le_iff₀ hv).mpr (hu S hs)⟩
    · filter_upwards [hm] with n hn
      unfold uniformProbability
      have hp : 0<((mSubsets (G n) (m n)).card:ℝ) := by rw [card_mSubsets];exact_mod_cast Nat.choose_pos hn
      apply (div_le_iff₀ hp).mpr
      rw [one_mul]
      exact_mod_cast Finset.card_filter_le _ _

end SharpSparseBases
