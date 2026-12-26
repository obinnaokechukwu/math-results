module
public import ChallengeData.PrescribedBudgetScale
public import ChallengeData.PrescribedBudgetLower
import Mathlib.Tactic

@[expose] public section

open Filter Topology

open scoped BigOperators

namespace SharpSparseBases.WeightedAsymptotic

variable {d : ℕ}

noncomputable def prescribedRowRaw (N m : ℝ) (t : Fin (d+1)→ℝ) (ε : ℝ) : ℝ :=
  (1-ε)*((d+2:ℕ):ℝ)/(d+1:ℕ)*m*budgetLambda N m t/Real.log N

noncomputable def prescribedRowBudget (N m : ℝ) (t : Fin (d+1)→ℝ) (ε : ℝ) : ℕ :=
  ⌊prescribedRowRaw N m t ε⌋₊

theorem prescribed_budget_probability_tendsto_zero (N m : ℕ→ℕ) (t : Fin (d+1)→ℕ→ℕ)
    (H : BudgetRange (fun n=>(N n:ℝ)) (fun n=>(m n:ℝ)) (fun i n=>(t i n:ℝ)))
    {ε : ℝ} (he : 0<ε) (he' : ε<1)
    (T : ∀ n,(Fin (d+2)→Fin (N n))→Fin (N n)) (hm : ∀ᶠ n in atTop,m n≤N n) :
    Tendsto (fun n=>uniformProbability (Fin (N n)) (m n)
      (fun S=>∃ B : Box (fun _ : Fin (d+2)=>Fin (N n)),
        (B 0).card≤prescribedRowBudget (N n) (m n) (fun i=>t i n) ε ∧
        (∀ i,(B i.succ).card≤t i n) ∧ Covers (T n) B S)) atTop (𝓝 0) := by
  sorry

theorem prescribed_budget_exists_hard (N m : ℕ→ℕ) (t : Fin (d+1)→ℕ→ℕ)
    (H : BudgetRange (fun n=>(N n:ℝ)) (fun n=>(m n:ℝ)) (fun i n=>(t i n:ℝ)))
    {ε : ℝ} (he : 0<ε) (he' : ε<1)
    (T : ∀ n,(Fin (d+2)→Fin (N n))→Fin (N n)) (hm : ∀ᶠ n in atTop,m n≤N n) :
    ∀ᶠ n in atTop,∃ S : Finset (Fin (N n)),S.card=m n ∧
      ¬∃ B : Box (fun _ : Fin (d+2)=>Fin (N n)),
        (B 0).card≤prescribedRowBudget (N n) (m n) (fun i=>t i n) ε ∧
        (∀ i,(B i.succ).card≤t i n) ∧ Covers (T n) B S := by
  sorry

end SharpSparseBases.WeightedAsymptotic

