module

public import CanonicalDyadicGridEnergy
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace TwoTapes.Schedule

/-- With a zero tail, the canonical grid energy is bounded by the prefix sample count. -/
theorem canonicalDyadicGridEnergy_prefix_le (S k T : ℕ) (v : ℕ → Fin k → ℝ)
    (hT : T ≤ (2 : ℕ) ^ S)
    (hUnit : ∀ t : ℕ, t < T → ∀ i : Fin k, (v t i) ^ 2 ≤ 1)
    (hTail : ∀ t : ℕ, T ≤ t → t < (2 : ℕ) ^ S → ∀ i : Fin k, v t i = 0) :
    let s : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) S (fun _ x => x - decrement x)
    let rows (h : ℕ) := (2 : ℕ) ^ (S - s h)
    let width (h : ℕ) := (2 : ℕ) ^ s h
    let D (w q : ℕ) (i : Fin k) : ℝ :=
      (Finset.range w).sum (fun t => v (q * w + t) i)
    let d (h q r : ℕ) (i : Fin k) : ℝ :=
      D (width (h + 1)) (q * arity (s h) + r) i
    let μ (h q : ℕ) (i : Fin k) : ℝ :=
      (Finset.range (arity (s h))).sum (fun r => d h q r i) / (arity (s h) : ℝ)
    let E (h q : ℕ) : ℝ :=
      ((Finset.range (arity (s h))).sum (fun r =>
        (Finset.univ : Finset (Fin k)).sum (fun i => (d h q r i - μ h q i) ^ 2))) /
        (width (h + 1) : ℝ)
    ∃ H : ℕ, H ≤ S ∧ s H = 0 ∧ (∀ h < H, 0 < s h) ∧
      (Finset.range H).sum (fun h => (Finset.range (rows h)).sum (E h)) ≤ (k : ℝ) * (T : ℝ) := by
  let N : ℕ := (2 : ℕ) ^ S
  let heads : Finset (Fin k) := Finset.univ
  let sample (t : ℕ) : ℝ := heads.sum (fun i => (v t i) ^ 2)
  let leaf : ℝ := (Finset.range N).sum sample
  let root : ℝ := (heads.sum (fun i =>
    ((Finset.range N).sum (fun t => v t i)) ^ 2)) / (N : ℝ)
  have rootNonneg : 0 ≤ root :=
    div_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg ((Finset.range N).sum (fun t => v t i))))
      (Nat.cast_nonneg N)
  have split : T + (N - T) = N :=
    (Nat.add_comm T (N - T)).trans (Nat.sub_add_cancel hT)
  have tailSample (r : ℕ) (hr : r < N - T) : sample (T + r) = 0 := by
    have hi : T + r < N := calc
      T + r < T + (N - T) := Nat.add_lt_add_left hr T
      _ = N := split
    calc
      sample (T + r) = heads.sum (fun _ => (0 : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hTail (T + r) (Nat.le_add_right T r) hi i, pow_two, zero_mul]
      _ = 0 := Finset.sum_const_zero
  have tailSum : (Finset.range (N - T)).sum (fun r => sample (T + r)) = 0 := by
    calc
      _ = (Finset.range (N - T)).sum (fun _ => (0 : ℝ)) :=
        Finset.sum_congr rfl (fun r hr => tailSample r (Finset.mem_range.mp hr))
      _ = 0 := Finset.sum_const_zero
  have leafPrefix : leaf = (Finset.range T).sum sample := by
    calc
      leaf = (Finset.range (T + (N - T))).sum sample :=
        congrArg (fun n : ℕ => (Finset.range n).sum sample) split.symm
      _ = (Finset.range T).sum sample +
          (Finset.range (N - T)).sum (fun r => sample (T + r)) :=
        Finset.sum_range_add sample T (N - T)
      _ = _ := by rw [tailSum, add_zero]
  have leafBound : leaf ≤ (T : ℝ) * (k : ℝ) := by
    calc
      leaf = (Finset.range T).sum sample := leafPrefix
      _ ≤ (Finset.range T).sum (fun _ => heads.sum (fun _ => (1 : ℝ))) :=
        Finset.sum_le_sum (fun t ht =>
          Finset.sum_le_sum (fun i _ => hUnit t (Finset.mem_range.mp ht) i))
      _ = (T : ℝ) * (k : ℝ) := by
        simp only [heads, Finset.sum_const, Finset.card_fin, Finset.card_range,
          nsmul_eq_mul, mul_one]
  obtain ⟨H, hH, hZero, hPositive, hAll⟩ := canonicalDyadicGridEnergy S k v
  refine ⟨H, hH, hZero, hPositive, ?_⟩
  refine le_trans (le_of_eq hAll) ?_
  change leaf - root ≤ (k : ℝ) * (T : ℝ)
  calc
    leaf - root ≤ leaf := sub_le_self leaf rootNonneg
    _ ≤ (T : ℝ) * (k : ℝ) := leafBound
    _ = _ := mul_comm (T : ℝ) (k : ℝ)

end TwoTapes.Schedule
