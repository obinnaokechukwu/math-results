module
public import SharpSparseBases.SparseSharpConclusions

/-! # Full-table and group sharp conclusions from the actual sparse upper theorem. -/
@[expose] public section
namespace SharpSparseBases
open Real Filter Topology
open scoped Pointwise
universe u

/-- Actual uniform eventual sparse-box upper property, all m-target sets,
not just a selected family. Row axis can be chosen. -/
def FullSparseUpper (h : ℕ) (G : ℕ→Type u) [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)]
    (m : ℕ→ℕ) (T : ∀ n,(Fin h→G n)→G n) : Prop :=
  ∀ row : Fin h,∀ ε : ℝ,0<ε→∀ᶠ n in atTop,∀ S : Finset (G n),S.card=m n→
    ∃ B : Box (fun _ : Fin h=>G n),Covers (T n) B S ∧
      (unitCost B:ℝ)≤(1+ε)*sparseValue h (Fintype.card (G n)) (m n) ∧
      (otherCost row B:ℝ)≤ε*sparseValue h (Fintype.card (G n)) (m n)

/-- Exact worst-case and typical unit box and common list asymptotics. -/
theorem fullLatin_sharp_of_upper {h : ℕ} (hh : 2≤h)
    (G : ℕ→Type u) [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)] [∀ n,Nonempty (G n)]
    (m : ℕ→ℕ) (T : ∀ n,LatinTable (fun _ : Fin h=>G n) (G n))
    (hm : ∀ᶠ n in atTop,m n≤Fintype.card (G n))
    (H : LowerCountingRange h (fun n=>(Fintype.card (G n):ℝ)) (fun n=>(m n:ℝ)) (fun _=>1))
    (hup : FullSparseUpper h G m (fun n=>(T n).map)) :
    let V : ℕ→ℝ := fun n=>sparseValue h (Fintype.card (G n)) (m n)
    ∀ c : Bool,
      let cost : ∀ n,Finset (G n)→ℕ := fun n S=>if c then commonMin (T n).map S else boxMin (T n).map S
      Tendsto (fun n=>(worstCosts (m n) (cost n):ℝ)/V n) atTop (𝓝 1) ∧
      ∀ ε : ℝ,0<ε→Tendsto (fun n=>uniformProbability (G n) (m n)
        (fun S=>1-ε≤(cost n S:ℝ)/V n ∧ (cost n S:ℝ)/V n≤1+ε)) atTop (𝓝 1) := by
  classical
  dsimp
  intro c
  let V : ℕ→ℝ := fun n=>sparseValue h (Fintype.card (G n)) (m n)
  let cost : ∀ n,Finset (G n)→ℕ := fun n S=>if c then commonMin (T n).map S else boxMin (T n).map S
  have hV := sparseValue_atTop hh _ _ H
  apply worst_and_typical_of_bounds G m V cost hm (hV.eventually_gt_atTop 0)
  · intro ε he
    filter_upwards [hup ⟨0,by omega⟩ ε he] with n hn
    intro S hs
    obtain ⟨B,hB,hcost,_⟩ := hn S hs
    cases c
    · exact (by exact_mod_cast boxMin_le (T n).map S B hB : (boxMin (T n).map S:ℝ)≤unitCost B).trans hcost
    · obtain ⟨C,hC,hCC⟩ := box_to_common (T n).map S B hB
      exact ((by exact_mod_cast commonMin_le (T n).map S C hC : (commonMin (T n).map S:ℝ)≤C.card).trans
        (by exact_mod_cast hCC)).trans hcost
  · intro ε he0 he1
    let q (n : ℕ) := lowerBudget h ε (Fintype.card (G n)) (m n) 1
    cases c
    · have hl := generic_box_lower_probability hh he0 he1 G m (fun n=>(T n).map) hm H
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      · filter_upwards [] with n; unfold uniformProbability; positivity
      · filter_upwards [H.N_atTop.eventually_gt_atTop 1,H.m_pos,hV.eventually_gt_atTop 0] with n hN hp hv
        apply uniformProbability_mono_event
        intro S hs
        change (boxMin (T n).map S:ℝ)≤(1-ε)*V n at hs
        obtain ⟨B,hB,hBc⟩ := boxMin_attained (T n).map S
          ⟨commonBox Finset.univ,fullLatin_cover (by omega) (T n) S⟩
        refine ⟨B,?_,hB⟩
        rw [hBc,sparseBudget_eq_floor hh hN hp]
        exact (Nat.le_floor_iff (by positivity : 0≤(1-ε)*V n)).mpr hs
    · have hl := generic_common_lower_probability hh he0 he1 G m (fun n=>(T n).map) hm H
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      · filter_upwards [] with n; unfold uniformProbability; positivity
      · filter_upwards [H.N_atTop.eventually_gt_atTop 1,H.m_pos,hV.eventually_gt_atTop 0] with n hN hp hv
        apply uniformProbability_mono_event
        intro S hs
        change (commonMin (T n).map S:ℝ)≤(1-ε)*V n at hs
        obtain ⟨B,hB,hBc⟩ := commonMin_attained (T n).map S
          ⟨Finset.univ,fullLatin_cover (by omega) (T n) S⟩
        refine ⟨B,?_,hB⟩
        rw [hBc,sparseBudget_eq_floor hh hN hp]
        exact (Nat.le_floor_iff (by positivity : 0≤(1-ε)*V n)).mpr hs

/-- Actual group basis minimum, literal common list product. -/
noncomputable def groupBasisMin {G : Type u} [Group G] [DecidableEq G] (h : ℕ) (S : Finset G)
    : ℕ :=
  minCost (fun q=>∃ B : Finset G,S⊆B^h ∧ B.card=q)

theorem groupBasisMin_eq_commonMin {G : Type u} [Group G] [DecidableEq G]
    (h : ℕ) (S : Finset G) : groupBasisMin h S=commonMin (groupLatinTable G h).map S := by
  unfold groupBasisMin commonMin
  congr 1
  funext q
  apply propext
  constructor <;> rintro ⟨B,hB,hq⟩ <;> refine ⟨B,?_,hq⟩
  · unfold Covers; rw [show (groupLatinTable G h).map=groupProduct by rfl,common_group_outputs_eq_pow];exact hB
  · unfold Covers at hB; rw [show (groupLatinTable G h).map=groupProduct by rfl,common_group_outputs_eq_pow] at hB;exact hB

/-- Actual all-group worst/typical result at source scale. -/
theorem group_sharp_of_upper {h : ℕ} (hh : 2≤h)
    (G : ℕ→Type u) [∀ n,Group (G n)] [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)]
    (m : ℕ→ℕ) (hm : ∀ᶠ n in atTop,m n≤Fintype.card (G n))
    (H : LowerCountingRange h (fun n=>(Fintype.card (G n):ℝ)) (fun n=>(m n:ℝ)) (fun _=>1))
    (hup : FullSparseUpper h G m (fun _n=>groupProduct)) :
    let V : ℕ→ℝ := fun n=>sparseValue h (Fintype.card (G n)) (m n)
    Tendsto (fun n=>(worstCosts (m n) (fun S : Finset (G n)=>groupBasisMin h S):ℝ)/V n) atTop (𝓝 1) ∧
      ∀ ε : ℝ,0<ε→Tendsto (fun n=>uniformProbability (G n) (m n)
        (fun S=>1-ε≤(groupBasisMin h S:ℝ)/V n ∧ (groupBasisMin h S:ℝ)/V n≤1+ε)) atTop (𝓝 1) := by
  simpa [groupBasisMin_eq_commonMin] using fullLatin_sharp_of_upper hh G m (fun n=>groupLatinTable (G n) h) hm H hup true

end SharpSparseBases
