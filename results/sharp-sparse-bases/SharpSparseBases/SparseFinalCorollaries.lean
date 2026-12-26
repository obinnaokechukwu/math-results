module
public import SharpSparseBases.SparseFullActual
/-! # Source critical typical coefficient and balanced-side lower bound. -/
@[expose] public section
namespace SharpSparseBases
open Real Filter Topology
universe u

/-- At critical target count the same leading constant holds with probability
tending to one, on the actual uniform target subset sample. -/
theorem group_critical_typical_actual (e : ℕ)
    (G : ℕ→Type u) [∀ n,Group (G n)] [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)]
    (hN : Tendsto (fun n=>(Fintype.card (G n):ℝ)) atTop atTop) :
    ∀ ε : ℝ,0<ε→Tendsto (fun n=>uniformProbability (G n) (criticalTargets (e+2) (Fintype.card (G n)))
      (fun S=> (1-ε)*(((e+2:ℕ):ℝ)^2/(e+2-1:ℕ))≤
            (groupBasisMin (e+2) S:ℝ)/criticalScale (e+2) (Fintype.card (G n)) ∧
        (groupBasisMin (e+2) S:ℝ)/criticalScale (e+2) (Fintype.card (G n))≤
          (1+ε)*(((e+2:ℕ):ℝ)^2/(e+2-1:ℕ)))) atTop (𝓝 1) := by
  classical
  let h := e+2
  let N : ℕ→ℝ := fun n=>Fintype.card (G n)
  let m : ℕ→ℕ := fun n=>criticalTargets h (N n)
  let V : ℕ→ℝ := fun n=>sparseValue h (N n) (m n)
  let C : ℝ := (h:ℝ)^2/(h-1:ℕ)
  have hh : 2≤h := by unfold h;omega
  have hC : 0<C := by
    unfold C
    exact div_pos (sq_pos_of_pos (by exact_mod_cast (show 0<h by omega))) (by exact_mod_cast (show 0<h-1 by omega))
  have H := criticalTargets_range hh N hN
  have hm : ∀ᶠ n in atTop,m n≤Fintype.card (G n) := by
    filter_upwards [criticalTargets_eventually_le hh N hN] with n hn
    unfold m N at *;exact_mod_cast hn
  have hupper := fullLatin_upper_actual e G m (fun n=>groupLatinTable (G n) (e+2)) hm H
  have ht := (group_sharp_of_upper hh G m hm H hupper).2
  have hV := sparseValue_atTop hh N (fun n=>(m n:ℝ)) H
  have hr := critical_sparseValue_ratio hh N hN
  intro ε he
  let δ := min (ε/4) (1/4)
  have hd : 0<δ := by unfold δ;positivity
  have hδ : δ≤ε/4 := min_le_left _ _
  have hδ1 : δ≤1/4 := min_le_right _ _
  have hδ2 : δ≤1 := by linarith
  have hx : 0≤1-δ := by linarith
  have hrl : (1-δ)*C<C := by nlinarith
  have hru : C<(1+δ)*C := by nlinarith
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (ht δ hd) tendsto_const_nhds
  · filter_upwards [hr.eventually (lt_mem_nhds hrl),hr.eventually (gt_mem_nhds hru),hV.eventually_gt_atTop 0] with n hl hu hv
    apply uniformProbability_mono_event
    intro S hs
    change 1-δ≤(groupBasisMin h S:ℝ)/V n ∧ _ at hs
    change (1-ε)*C≤(groupBasisMin h S:ℝ)/criticalScale h (N n) ∧
      (groupBasisMin h S:ℝ)/criticalScale h (N n)≤(1+ε)*C
    have heq : (groupBasisMin h S:ℝ)/criticalScale h (N n)=
      ((groupBasisMin h S:ℝ)/V n)*(V n/criticalScale h (N n)) := by
      have hv' : V n≠0 := hv.ne'
      field_simp [hv']
    rw [heq]
    have hlow : (1-ε)≤(1-δ)^2 := by nlinarith
    have hupp : (1+δ)^2≤1+ε := by nlinarith [mul_nonneg hd.le (show 0≤1/4-δ by linarith)]
    constructor
    · calc
        _ ≤ (1-δ)^2*C := mul_le_mul_of_nonneg_right hlow hC.le
        _ = (1-δ)*((1-δ)*C) := by ring
        _ ≤ _ := mul_le_mul hs.1 hl.le (mul_nonneg hx hC.le) (by positivity)
    · calc
        _ ≤ (1+δ)*((1+δ)*C) := mul_le_mul hs.2 hu.le (by
          exact (mul_nonneg hx hC.le).trans hl.le) (by positivity)
        _ = (1+δ)^2*C := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hupp hC.le
  · filter_upwards [hm] with n hn
    unfold uniformProbability
    have hp : 0<((mSubsets (G n) (m n)).card:ℝ) := by rw [card_mSubsets];exact_mod_cast Nat.choose_pos hn
    apply (div_le_iff₀ hp).mpr
    rw [one_mul]
    exact_mod_cast Finset.card_filter_le _ _

/-- Balanced side leading lower bound follows from the actual total-cost
lower probability; no independence of side lengths is assumed. -/
theorem balanced_sides_lower_probability {h : ℕ} (hh : 2≤h) {ε : ℝ} (he0 : 0<ε) (he1 : ε<1)
    (G : ℕ→Type u) [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)] [∀ n,Nonempty (G n)]
    (m : ℕ→ℕ) (T : ∀ n,(Fin h→G n)→G n)
    (hm : ∀ᶠ n in atTop,m n≤Fintype.card (G n))
    (H : LowerCountingRange h (fun n=>(Fintype.card (G n):ℝ)) (fun n=>(m n:ℝ)) (fun _=>1)) :
    Tendsto (fun n=>uniformProbability (G n) (m n) (fun S=>
      ∃ B : Box (fun _ : Fin h=>G n),Covers (T n) B S ∧
        ∀ i,((B i).card:ℝ)≤(1-ε)*sparseValue h (Fintype.card (G n)) (m n)/h)) atTop (𝓝 0) := by
  have hlo := generic_box_lower_probability hh he0 he1 G m T hm H
  have hV := sparseValue_atTop hh _ _ H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlo
  · filter_upwards [] with n; unfold uniformProbability; positivity
  · filter_upwards [H.N_atTop.eventually_gt_atTop 1,H.m_pos,hV.eventually_gt_atTop 0] with n hn hmn hv
    apply uniformProbability_mono_event
    intro S hS
    obtain ⟨B,hB,hsize⟩ := hS
    refine ⟨B,?_,hB⟩
    rw [sparseBudget_eq_floor hh hn hmn]
    apply (Nat.le_floor_iff (by positivity)).mpr
    unfold unitCost
    push_cast
    calc
      _ ≤ ∑ _i : Fin h,(1-ε)*sparseValue h (Fintype.card (G n)) (m n)/h := Finset.sum_le_sum (fun i _=>hsize i)
      _ = _ := by
        simp
        have h0 : (h:ℝ)≠0 := by positivity
        field_simp [h0]

end SharpSparseBases
