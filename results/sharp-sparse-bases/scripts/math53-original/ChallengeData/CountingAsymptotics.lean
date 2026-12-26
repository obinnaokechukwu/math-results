module
public import ChallengeData.CountingLower
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open Filter Topology

open scoped BigOperators

namespace SharpSparseBases

noncomputable def lowerJ (h : ℕ) (N m P : ℝ) : ℝ :=
  Real.log (N*(Real.log N)^h*P/m^h)

noncomputable def lowerCoeff (h : ℕ) (ε : ℝ) : ℝ :=
  (1-ε)*h/(h-1:ℕ)

noncomputable def lowerRawBudget (h : ℕ) (ε N m P : ℝ) : ℝ :=
  lowerCoeff h ε*m*lowerJ h N m P/Real.log N

noncomputable def lowerBudget (h : ℕ) (ε N m P : ℝ) : ℕ :=
  ⌊lowerRawBudget h ε N m P⌋₊

structure LowerCountingRange (h : ℕ) (N m P : ℕ→ℝ) : Prop where
  N_atTop : Tendsto N atTop atTop
  m_pos : ∀ᶠ n in atTop,0<m n
  P_pos : ∀ᶠ n in atTop,0<P n
  P_small : Tendsto (fun n ↦ Real.log (P n)/Real.log (N n)) atTop (𝓝 0)
  J_atTop : Tendsto (fun n ↦ lowerJ h (N n) (m n) (P n)) atTop atTop
  J_small : Tendsto (fun n ↦ lowerJ h (N n) (m n) (P n)/Real.log (N n)) atTop (𝓝 0)

noncomputable def lowerLogExpression (h : ℕ) (N m P : ℝ) (q : ℕ) : ℝ :=
  Real.log ((q:ℝ)+1)+(q:ℝ)*Real.log (Real.exp 1*h*N/q)+m*Real.log ((q:ℝ)^h/(N*P))

theorem lower_count_log_limit {h : ℕ} (hh : 2≤h) {ε : ℝ} (he : ε<1)
    (N m P : ℕ→ℝ) (H : LowerCountingRange h N m P) :
    Tendsto (fun n ↦ lowerLogExpression h (N n) (m n) (P n)
      (lowerBudget h ε (N n) (m n) (P n))/(m n*lowerJ h (N n) (m n) (P n)))
      atTop (𝓝 (-ε)) := by
  sorry

theorem weighted_box_probability_tendsto_zero {h : ℕ} (hh : 2≤h) {ε : ℝ}
    (he0 : 0<ε) (he1 : ε<1) (N m : ℕ→ℕ)
    (T : ∀ n,(Fin h→Fin (N n))→Fin (N n))
    (w : ℕ→Fin h→ℝ) (hw : ∀ᶠ n in atTop,∀ i,1≤w n i)
    (hm : ∀ᶠ n in atTop,m n≤N n)
    (H : LowerCountingRange h (fun n ↦ (N n:ℝ)) (fun n ↦ (m n:ℝ)) (fun n ↦ ∏ i,w n i)) :
    Tendsto (fun n ↦ uniformProbability (Fin (N n)) (m n)
      (fun S ↦ ∃ B : Box (fun _ : Fin h ↦ Fin (N n)),
        weightedCost (w n) B≤(lowerBudget h ε (N n) (m n) (∏ i,w n i):ℝ) ∧
        Covers (T n) B S)) atTop (𝓝 0) := by
  sorry

theorem common_list_probability_tendsto_zero {h : ℕ} (hh : 2≤h) {ε : ℝ}
    (he0 : 0<ε) (he1 : ε<1) (N m : ℕ→ℕ)
    (T : ∀ n,(Fin h→Fin (N n))→Fin (N n))
    (hm : ∀ᶠ n in atTop,m n≤N n)
    (H : LowerCountingRange h (fun n ↦ (N n:ℝ)) (fun n ↦ (m n:ℝ)) (fun _ ↦ 1)) :
    Tendsto (fun n ↦ uniformProbability (Fin (N n)) (m n)
      (fun S ↦ ∃ B : Finset (Fin (N n)),B.card≤lowerBudget h ε (N n) (m n) 1 ∧
        Covers (T n) (commonBox B) S)) atTop (𝓝 0) := by
  sorry

noncomputable def criticalTargets (h : ℕ) (N : ℝ) : ℕ :=
  ⌊N^((1:ℝ)/h)⌋₊

end SharpSparseBases

