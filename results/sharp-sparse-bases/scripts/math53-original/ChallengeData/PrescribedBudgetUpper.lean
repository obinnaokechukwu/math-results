module
public import ChallengeData.PrescribedBudgetScale
public import ChallengeData.WeightedSourceRange
import Mathlib.Tactic

@[expose] public section

open Filter Topology

open scoped BigOperators

namespace SharpSparseBases.WeightedAsymptotic

variable {d : ℕ}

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
  sorry

end SharpSparseBases.WeightedAsymptotic

