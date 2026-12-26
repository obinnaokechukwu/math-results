module
public import SharpSparseBases.SparseFullTableConclusions
public import SharpSparseBases.SparseBalanced

/-! # Exact critical scale, padding and all-group leading constant. -/
@[expose] public section
namespace SharpSparseBases
open Real Filter Topology
open scoped Pointwise
universe u

noncomputable def criticalScale (h : ℕ) (N : ℝ) : ℝ :=
  N^((1:ℝ)/h)*log (log N)/log N

theorem critical_sparseValue_ratio {h : ℕ} (hh : 2≤h) (N : ℕ→ℝ)
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun n=>sparseValue h (N n) (criticalTargets h (N n))/criticalScale h (N n))
      atTop (𝓝 ((h:ℝ)^2/(h-1:ℕ))) := by
  let V (n : ℕ) := sparseValue h (N n) (criticalTargets h (N n))
  let q (n : ℕ) := (lowerBudget h 0 (N n) (criticalTargets h (N n)) 1:ℝ)
  let S (n : ℕ) := criticalScale h (N n)
  have H := criticalTargets_range hh N hN
  have hV : Tendsto V atTop atTop := sparseValue_atTop hh _ _ H
  have hf : Tendsto (fun n=>q n/V n) atTop (𝓝 1) := by
    apply (tendsto_nat_floor_div_atTop.comp hV).congr'
    filter_upwards [hN.eventually_gt_atTop 1,H.m_pos] with n hn hm
    unfold q V
    rw [sparseBudget_eq_floor hh hn hm]
    simp
  have hq : Tendsto (fun n=>q n/S n) atTop (𝓝 ((h:ℝ)^2/(h-1:ℕ))) := by
    simpa [q,S,criticalScale] using critical_lower_budget_constant (h:=h) (ε:=0) hh (by norm_num) N hN
  have ht := hq.div hf (by norm_num : (1:ℝ)≠0)
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [hf.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1)),hV.eventually_gt_atTop 0] with n hqn hv
  have hqpos : 0<q n := by
    rcases div_pos_iff.mp hqn with h|h
    · exact h.1
    · exact False.elim (not_lt_of_ge hv.le h.2)
  change (q n/S n)/(q n/V n)=V n/S n
  rw [div_div_eq_mul_div]
  calc
    _ = (q n/q n)*(V n/S n) := by ring
    _ = _ := by rw [div_self hqpos.ne',one_mul]

theorem groupBasisMin_mono {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    {h : ℕ} (hh : 0<h) {S T : Finset G} (hST : S⊆T) :
    groupBasisMin h S≤groupBasisMin h T := by
  rw [groupBasisMin_eq_commonMin,groupBasisMin_eq_commonMin]
  obtain ⟨B,hB,hcard⟩ := commonMin_attained (groupLatinTable G h).map T
    ⟨Finset.univ,fullLatin_cover hh (groupLatinTable G h) T⟩
  rw [←hcard]
  exact commonMin_le _ _ _ (hST.trans hB)

/-- Worst over at most m targets, with true padding to exactly m. -/
noncomputable def worstCostsAtMost {A : Type u} [Fintype A] (m : ℕ)
    (cost : Finset A→ℕ) : ℕ := (smallLists A m).sup cost

theorem worstCostsAtMost_eq {A : Type u} [Fintype A] [DecidableEq A] (m : ℕ)
    (hm : m≤Fintype.card A) (cost : Finset A→ℕ)
    (hmono : ∀ S T : Finset A,S⊆T→cost S≤cost T) :
    worstCostsAtMost m cost=worstCosts m cost := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro S hS
    obtain ⟨T,hST,hT⟩ := pad_to_card S m (mem_smallLists.mp hS) hm
    exact (hmono S T hST).trans (le_worstCosts m cost T hT)
  · apply Finset.sup_le
    intro S hS
    exact Finset.le_sup (mem_smallLists.mpr (mem_mSubsets.mp hS).le)

theorem group_critical_worst_of_upper {h : ℕ} (hh : 2≤h)
    (G : ℕ→Type u) [∀ n,Group (G n)] [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)]
    (hN : Tendsto (fun n=>(Fintype.card (G n):ℝ)) atTop atTop)
    (hup : FullSparseUpper h G (fun n=>criticalTargets h (Fintype.card (G n))) (fun _n=>groupProduct)) :
    Tendsto (fun n=>(worstCostsAtMost (criticalTargets h (Fintype.card (G n))) (groupBasisMin (G:=G n) h):ℝ)/
      criticalScale h (Fintype.card (G n))) atTop (𝓝 ((h:ℝ)^2/(h-1:ℕ))) := by
  let N : ℕ→ℝ := fun n=>Fintype.card (G n)
  let m : ℕ→ℕ := fun n=>criticalTargets h (N n)
  have H := criticalTargets_range hh N hN
  have hm : ∀ᶠ n in atTop,m n≤Fintype.card (G n) := by
    filter_upwards [criticalTargets_eventually_le hh N hN] with n hn
    unfold m N at *
    exact_mod_cast hn
  have hW := (group_sharp_of_upper hh G m hm H hup).1
  have hratio := critical_sparseValue_ratio hh N hN
  have hV := sparseValue_atTop hh N (fun n=>(m n:ℝ)) H
  have ht := hW.mul hratio
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [hm,hV.eventually_gt_atTop 0] with n hmn hVn
  change (worstCosts (m n) (groupBasisMin (G:=G n) h):ℝ)/sparseValue h (N n) (m n) *
    (sparseValue h (N n) (m n)/criticalScale h (N n))=
    (worstCostsAtMost (m n) (groupBasisMin (G:=G n) h):ℝ)/criticalScale h (N n)
  rw [worstCostsAtMost_eq (m n) hmn _ (fun S T hST=>groupBasisMin_mono (by omega) hST)]
  field_simp [hVn.ne']

end SharpSparseBases
