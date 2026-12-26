module

public import CanonicalFiniteDyadicSchedule
public import ContiguousLevelEnergy

@[expose] public section

namespace TwoTapes.Schedule

/-- Finite energy on the complete dyadic grid, with the canonical arity at each level. -/
theorem canonicalDyadicGridEnergy (S k : ℕ) (v : ℕ → Fin k → ℝ) :
    let s : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) S (fun _ x => x - decrement x)
    let rows (h : ℕ) := (2 : ℕ) ^ (S - s h)
    let width (h : ℕ) := (2 : ℕ) ^ s h
    let N := (2 : ℕ) ^ S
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
      (Finset.range H).sum (fun h => (Finset.range (rows h)).sum (E h)) =
        (Finset.range N).sum (fun t =>
          (Finset.univ : Finset (Fin k)).sum (fun i => (v t i) ^ 2)) -
        ((Finset.univ : Finset (Fin k)).sum (fun i =>
          ((Finset.range N).sum (fun t => v t i)) ^ 2)) / (N : ℝ) := by
  let s : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) S (fun _ x => x - decrement x)
  let rows (h : ℕ) := (2 : ℕ) ^ (S - s h)
  let width (h : ℕ) := (2 : ℕ) ^ s h
  let N := (2 : ℕ) ^ S
  let heads : Finset (Fin k) := Finset.univ
  let D (w q : ℕ) (i : Fin k) : ℝ :=
    (Finset.range w).sum (fun t => v (q * w + t) i)
  let d (h q r : ℕ) (i : Fin k) : ℝ :=
    D (width (h + 1)) (q * arity (s h) + r) i
  let μ (h q : ℕ) (i : Fin k) : ℝ :=
    (Finset.range (arity (s h))).sum (fun r => d h q r i) / (arity (s h) : ℝ)
  let E (h q : ℕ) : ℝ :=
    ((Finset.range (arity (s h))).sum (fun r => heads.sum (fun i => (d h q r i - μ h q i) ^ 2))) /
      (width (h + 1) : ℝ)
  let Q (w q : ℕ) : ℝ := (heads.sum (fun i => (D w q i) ^ 2)) / (w : ℝ)
  let P (h : ℕ) : ℝ := (Finset.range (rows h)).sum (Q (width h))
  let leaf : ℝ := (Finset.range N).sum (fun t => heads.sum (fun i => (v t i) ^ 2))
  let root : ℝ := (heads.sum (fun i =>
    ((Finset.range N).sum (fun t => v t i)) ^ 2)) / (N : ℝ)
  obtain ⟨H, hH, hStart, hZero, hStep, _, hCount, hTerminal⟩ := canonicalFiniteDyadicSchedule S
  have hs0 : s 0 = S := hStart
  have hsH : s H = 0 := hZero
  have hRows (h : ℕ) (hh : h < H) : rows (h + 1) = rows h * arity (s h) :=
    hCount h hh
  have hWidth (h : ℕ) (hh : h < H) : width h = arity (s h) * width (h + 1) := by
    have exponent : s h = decrement (s h) + s (h + 1) :=
      (hStep h hh).2.symm.trans (Nat.add_comm (s (h + 1)) (decrement (s h)))
    calc
      width h = (2 : ℕ) ^ (decrement (s h) + s (h + 1)) :=
        congrArg (fun n : ℕ => (2 : ℕ) ^ n) exponent
      _ = arity (s h) * width (h + 1) := Nat.pow_add 2 (decrement (s h)) (s (h + 1))
  -- Each level uses its own canonical arity on the same ordered samples.
  have hLevel (h : ℕ) (hh : h < H) :
      (Finset.range (rows h)).sum (E h) = P (h + 1) - P h := by
    have hArity : 0 < arity (s h) := Nat.pow_pos (Nat.succ_pos 1)
    have hPositive : 0 < width (h + 1) := Nat.pow_pos (Nat.succ_pos 1)
    have step := TwoTapes.contiguousLevelEnergy (rows h) (arity (s h)) (width (h + 1))
      k v hArity hPositive
    change (Finset.range (rows h)).sum (E h) =
      (Finset.range (rows h * arity (s h))).sum (Q (width (h + 1))) -
        (Finset.range (rows h)).sum (Q (arity (s h) * width (h + 1))) at step
    rw [← hRows h hh, ← hWidth h hh] at step
    exact step
  have hRoot : P 0 = root := by
    simp only [P, rows, width, N, root, Q, D, hs0, Nat.sub_self, Nat.pow_zero,
      Finset.sum_range_one, Nat.zero_mul, Nat.zero_add]
  have hRowsEnd : rows H = N := hTerminal
  have hWidthEnd : width H = 1 := by simp only [width, hsH, Nat.pow_zero]
  have hLeaf : P H = leaf := by
    simp only [P, hRowsEnd, hWidthEnd, leaf, Q, D,
      Finset.sum_range_one, Nat.mul_one, Nat.add_zero, Nat.cast_one, div_one]
  refine ⟨H, hH, hsH, fun h hh => (hStep h hh).1, ?_⟩
  change (Finset.range H).sum (fun h => (Finset.range (rows h)).sum (E h)) = leaf - root
  calc
    _ = (Finset.range H).sum (fun h => P (h + 1) - P h) :=
      Finset.sum_congr rfl (fun h hh => hLevel h (Finset.mem_range.mp hh))
    _ = P H - P 0 := Finset.sum_range_sub P H
    _ = leaf - root := congrArg₂ (fun a c : ℝ => a - c) hLeaf hRoot

end TwoTapes.Schedule
