module

public import ContiguousEnergyVariance
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace TwoTapes

/-- For one contiguous level of equal-sized blocks, the sum of the
child variances is the increase in squared-displacement potential. -/
theorem contiguousLevelEnergy
    (parents b m k : ℕ) (v : ℕ → Fin k → ℝ) (hb : 0 < b) (_hm : 0 < m) :
    let D (width q : ℕ) (i : Fin k) : ℝ :=
      (Finset.range width).sum (fun t => v (q * width + t) i)
    let Q (width q : ℕ) : ℝ :=
      ((Finset.univ : Finset (Fin k)).sum (fun i => (D width q i) ^ 2)) / (width : ℝ)
    let d (q r : ℕ) (i : Fin k) : ℝ := D m (q * b + r) i
    let μ (q : ℕ) (i : Fin k) : ℝ :=
      (Finset.range b).sum (fun r => d q r i) / (b : ℝ)
    let E (q : ℕ) : ℝ :=
      ((Finset.range b).sum (fun r =>
        (Finset.univ : Finset (Fin k)).sum (fun i => (d q r i - μ q i) ^ 2))) / (m : ℝ)
    (Finset.range parents).sum E =
      (Finset.range (parents * b)).sum (Q m) -
        (Finset.range parents).sum (Q (b * m)) := by
  let heads : Finset (Fin k) := Finset.univ
  let D (width q : ℕ) (i : Fin k) : ℝ :=
    (Finset.range width).sum (fun t => v (q * width + t) i)
  let Q (width q : ℕ) : ℝ := (heads.sum (fun i => (D width q i) ^ 2)) / (width : ℝ)
  let d (q r : ℕ) (i : Fin k) : ℝ := D m (q * b + r) i
  let μ (q : ℕ) (i : Fin k) : ℝ := (Finset.range b).sum (fun r => d q r i) / (b : ℝ)
  let E (q : ℕ) : ℝ :=
    ((Finset.range b).sum (fun r => heads.sum (fun i => (d q r i - μ q i) ^ 2))) / (m : ℝ)
  -- Contiguous rows of a fixed width concatenate into the ordinary range.
  have rowMajor (f : ℕ → ℝ) (w n : ℕ) :
      (Finset.range n).sum (fun q => (Finset.range w).sum (fun r => f (q * w + r))) =
        (Finset.range (n * w)).sum f := by
    induction n with
    | zero => simp only [Nat.zero_mul, Finset.range_zero, Finset.sum_empty]
    | succ n ih =>
      rw [Finset.sum_range_succ (fun q => (Finset.range w).sum (fun r => f (q * w + r))) n,
        ih, Nat.succ_mul n w, Finset.sum_range_add f (n * w) w]
  have commute (f : ℕ → Fin k → ℝ) (n : ℕ) :
      (Finset.range n).sum (fun r => heads.sum (f r)) =
        heads.sum (fun i => (Finset.range n).sum (fun r => f r i)) := by
    induction n with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, Finset.sum_const_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ (fun r => heads.sum (f r)) n, ih, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ =>
        (Finset.sum_range_succ (fun r => f r i) n).symm)
  have divideSum {α : Type} (s : Finset α) (f : α → ℝ) (x : ℝ) :
      s.sum f / x = s.sum (fun i => f i / x) := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  have parentDisplacement (q : ℕ) (i : Fin k) :
      (Finset.range b).sum (fun r => d q r i) = D (b * m) q i := by
    calc
      _ = (Finset.range b).sum (fun r =>
          (Finset.range m).sum (fun t => v (q * (b * m) + (r * m + t)) i)) := by
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro t _
        have index : (q * b + r) * m + t = q * (b * m) + (r * m + t) := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
        exact congrArg (fun u : ℕ => v u i) index
      _ = _ := rowMajor (fun u => v (q * (b * m) + u) i) m b
  have coordinate (q : ℕ) (i : Fin k) :
      (Finset.range b).sum (fun r => (d q r i - μ q i) ^ 2) / (m : ℝ) =
        (Finset.range b).sum (fun r => (d q r i) ^ 2 / (m : ℝ)) -
          (D (b * m) q i) ^ 2 / ((b * m : ℕ) : ℝ) := by
    calc
      _ = (Finset.range b).sum (fun r => (d q r i) ^ 2) / (m : ℝ) -
          ((Finset.range b).sum (fun r => d q r i)) ^ 2 / ((b : ℝ) * (m : ℝ)) :=
        equal_child_mass_difference b (Nat.ne_of_gt hb) (m : ℝ) (fun r => d q r i)
      _ = _ := by
        rw [divideSum (Finset.range b) (fun r => (d q r i) ^ 2) (m : ℝ),
          parentDisplacement q i, Nat.cast_mul]
  have localEnergy (q : ℕ) :
      E q = (Finset.range b).sum (fun r => Q m (q * b + r)) - Q (b * m) q := by
    calc
      E q = heads.sum (fun i =>
          (Finset.range b).sum (fun r => (d q r i - μ q i) ^ 2) / (m : ℝ)) := by
        change ((Finset.range b).sum
          (fun r => heads.sum (fun i => (d q r i - μ q i) ^ 2))) / (m : ℝ) = _
        rw [commute (fun r i => (d q r i - μ q i) ^ 2) b]
        exact divideSum heads (fun i => (Finset.range b).sum (fun r => (d q r i - μ q i) ^ 2)) (m : ℝ)
      _ = heads.sum (fun i =>
          (Finset.range b).sum (fun r => (d q r i) ^ 2 / (m : ℝ)) -
            (D (b * m) q i) ^ 2 / ((b * m : ℕ) : ℝ)) :=
        Finset.sum_congr rfl (fun i _ => coordinate q i)
      _ = heads.sum (fun i => (Finset.range b).sum (fun r => (d q r i) ^ 2 / (m : ℝ))) -
          heads.sum (fun i => (D (b * m) q i) ^ 2 / ((b * m : ℕ) : ℝ)) :=
        Finset.sum_sub_distrib (fun i => (Finset.range b).sum (fun r => (d q r i) ^ 2 / (m : ℝ)))
          (fun i => (D (b * m) q i) ^ 2 / ((b * m : ℕ) : ℝ))
      _ = _ := by
        rw [← commute (fun r i => (d q r i) ^ 2 / (m : ℝ)) b,
          ← divideSum heads (fun i => (D (b * m) q i) ^ 2) ((b * m : ℕ) : ℝ)]
        apply congrArg (fun x : ℝ => x - Q (b * m) q)
        exact Finset.sum_congr rfl (fun r _ =>
          (divideSum heads (fun i => (d q r i) ^ 2) (m : ℝ)).symm)
  change (Finset.range parents).sum E =
    (Finset.range (parents * b)).sum (Q m) - (Finset.range parents).sum (Q (b * m))
  calc
    _ = (Finset.range parents).sum
        (fun q => (Finset.range b).sum (fun r => Q m (q * b + r)) - Q (b * m) q) :=
      Finset.sum_congr rfl (fun q _ => localEnergy q)
    _ = (Finset.range parents).sum (fun q => (Finset.range b).sum (fun r => Q m (q * b + r))) -
        (Finset.range parents).sum (Q (b * m)) :=
      Finset.sum_sub_distrib (fun q => (Finset.range b).sum (fun r => Q m (q * b + r))) (Q (b * m))
    _ = _ := congrArg (fun x : ℝ => x - (Finset.range parents).sum (Q (b * m)))
      (rowMajor (Q m) b parents)

end TwoTapes
