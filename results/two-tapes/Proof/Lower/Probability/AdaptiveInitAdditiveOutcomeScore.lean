module

public import AdaptiveInitFiniteOutcomeListLaw

@[expose] public section

namespace TwoTapes.AdaptiveCube

def scoreTotal (score : W → Nat) (ws : List W) : Nat := (ws.map score).sum

theorem scoreTotal_peel (score : W → Nat) (ws : List W) :
    scoreTotal score ws = countOn (fun w => decide (0 < score w)) ws +
      scoreTotal (fun w => score w - 1) ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      have atom : score w =
          (if 0 < score w then 1 else 0) + (score w - 1) := by
        by_cases hp : 0 < score w <;> simp [hp] <;> omega
      by_cases h : 0 < score w
      · simp [scoreTotal, countOn, h] at ih ⊢
        omega
      · simp [scoreTotal, countOn, h] at ih ⊢
        omega

private theorem scoreTotal_zero (score : W → Nat) (ws : List W)
    (zero : ∀ w ∈ ws, score w = 0) : scoreTotal score ws = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      have hz := zero w (List.mem_cons_self ..)
      have tail := ih (fun w hw => zero w (List.mem_cons_of_mem _ hw))
      change score w + scoreTotal score ws = 0
      rw [hz, tail]

theorem scoreTotal_mono_on (left right : W → Nat) (ws : List W)
    (le : ∀ w ∈ ws, left w ≤ right w) : scoreTotal left ws ≤ scoreTotal right ws := by
  induction ws with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
      exact Nat.add_le_add (le w (List.mem_cons_self ..))
        (ih (fun v hv => le v (List.mem_cons_of_mem _ hv)))

theorem scoreTotal_indicator (pick : W → Bool) (ws : List W) :
    scoreTotal (fun w => if pick w then 1 else 0) ws = countOn pick ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      cases h : pick w <;> simp [scoreTotal, countOn, h] at ih ⊢ <;> omega

theorem scoreTotal_mul_left (k : Nat) (score : W → Nat) (ws : List W) :
    scoreTotal (fun w => k * score w) ws = k * scoreTotal score ws := by
  induction ws with
  | nil => simp [scoreTotal]
  | cons w ws ih =>
      change k * score w + scoreTotal (fun w => k * score w) ws =
        k * (score w + scoreTotal score ws)
      rw [ih, Nat.mul_add]

/-- Exact integer transfer of any common bounded additive outcome score.
Only Boolean outcome counts are inputs. -/
theorem normalized_additive_outcome_score
    (left : X → Z) (right : Y → Z) (xs : List X) (ys : List Y)
    (lSize rSize B : Nat) (score : Z → Nat)
    (lb : ∀ x ∈ xs, score (left x) ≤ B)
    (rb : ∀ y ∈ ys, score (right y) ≤ B)
    (events : ∀ pick : Z → Bool, countOn (fun w => pick (left w)) xs * rSize =
      countOn (fun w => pick (right w)) ys * lSize) :
    scoreTotal (fun w => score (left w)) xs * rSize =
      scoreTotal (fun w => score (right w)) ys * lSize := by
  induction B generalizing score with
  | zero =>
      rw [scoreTotal_zero _ _ (fun w hw => Nat.eq_zero_of_le_zero (lb w hw)),
        scoreTotal_zero _ _ (fun w hw => Nat.eq_zero_of_le_zero (rb w hw))]
      simp
  | succ B ih =>
      have lb' : ∀ x ∈ xs, score (left x) - 1 ≤ B := by
        intro x hx
        have h := lb x hx
        omega
      have rb' : ∀ y ∈ ys, score (right y) - 1 ≤ B := by
        intro y hy
        have h := rb y hy
        omega
      rw [scoreTotal_peel (fun w => score (left w)) xs,
        scoreTotal_peel (fun w => score (right w)) ys, Nat.add_mul, Nat.add_mul,
        events (fun o => decide (0 < score o)), ih (fun o => score o - 1) lb' rb']


theorem score_le_scoreTotal_of_mem (score : W → Nat) (ws : List W)
    (w : W) (member : w ∈ ws) : score w ≤ scoreTotal score ws := by
  induction ws with
  | nil => simp at member
  | cons x xs ih =>
      change score w ≤ score x + scoreTotal score xs
      rcases List.mem_cons.mp member with equal | tail
      · subst x
        exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih tail) (Nat.le_add_left _ _)

theorem normalized_finite_additive_outcome_score
    (left : X → Z) (right : Y → Z) (xs : List X) (ys : List Y)
    (lSize rSize : Nat) (score : Z → Nat)
    (events : ∀ pick : Z → Bool, countOn (fun w => pick (left w)) xs * rSize =
      countOn (fun w => pick (right w)) ys * lSize) :
    scoreTotal (fun w => score (left w)) xs * rSize =
      scoreTotal (fun w => score (right w)) ys * lSize := by
  let a := scoreTotal (fun x => score (left x)) xs
  let b := scoreTotal (fun y => score (right y)) ys
  apply normalized_additive_outcome_score left right xs ys lSize rSize (a+b) score
  · intro x hx
    have h : score (left x) ≤ a := score_le_scoreTotal_of_mem (fun w => score (left w)) xs x hx
    exact Nat.le_trans h (Nat.le_add_right a b)
  · intro y hy
    have h : score (right y) ≤ b := score_le_scoreTotal_of_mem (fun w => score (right w)) ys y hy
    exact Nat.le_trans h (Nat.le_add_left b a)
  · exact events

end TwoTapes.AdaptiveCube
