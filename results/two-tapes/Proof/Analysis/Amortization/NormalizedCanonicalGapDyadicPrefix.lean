module

public import NormalizedCanonicalTaggedDyadicPrefix
public import ChildFirstPrefixGap

@[expose] public section

namespace TwoTapes.Schedule

/-- Abstract canonical prefix accounting with supplied numerical gaps. -/
theorem normalizedCanonicalGapDyadicPrefix {ι : Type} :
    let s (j : ℕ) : ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ) j (fun _ x => x - decrement x)
    ∃ H : ℕ → ℕ,
      (∀ j : ℕ, H j ≤ j ∧ s j 0 = j ∧ s j (H j) = 0 ∧
        (∀ l : ℕ, l < H j →
          0 < s j l ∧ s j (l + 1) + decrement (s j l) = s j l) ∧
        (∀ l : ℕ, l ≤ H j →
          (2 : ℕ) ^ (j - s j l) * 2 ^ (s j l) = 2 ^ j) ∧
        (∀ l : ℕ, l < H j →
          (2 : ℕ) ^ (j - s j (l + 1)) = 2 ^ (j - s j l) * arity (s j l)) ∧
        (2 : ℕ) ^ (j - s j (H j)) = 2 ^ j) ∧
      (∃ J : ℕ, 2 ^ 25 ≤ J ∧
        ∀ (S T k : ℕ) (cost : ℕ → ℕ)
          (nodes : ℕ → Finset ι) (level : ℕ → ι → ℕ)
          (tag : ℕ → ι → Σ _ : ℕ, ℕ) (sample : ℕ → ℕ → Fin k → ℝ)
          (failed : ℕ → ι → Bool) (energy : ℕ → ι → ℝ) (Λ₀ : ℝ),
          0 ≤ Λ₀ → 2 ^ S ≤ T →
          (∀ j : ℕ, J ≤ j → j ≤ S → ∀ i ∈ nodes j,
            level j i < H j ∧ 0 ≤ energy j i) →
          (∀ j : ℕ, J ≤ j → j ≤ S →
            let rows (h : ℕ) := (2 : ℕ) ^ (j - s j h)
            let width (h : ℕ) := (2 : ℕ) ^ s j h
            let D (w q : ℕ) (i : Fin k) : ℝ :=
              (Finset.range w).sum (fun t => sample j (q * w + t) i)
            let d (h q r : ℕ) (i : Fin k) : ℝ :=
              D (width (h + 1)) (q * arity (s j h) + r) i
            let μ (h q : ℕ) (i : Fin k) : ℝ :=
              (Finset.range (arity (s j h))).sum (fun r => d h q r i) / (arity (s j h) : ℝ)
            let E (h q : ℕ) : ℝ :=
              ((Finset.range (arity (s j h))).sum (fun r =>
                (Finset.univ : Finset (Fin k)).sum (fun i => (d h q r i - μ h q i) ^ 2))) /
                (width (h + 1) : ℝ)
            Set.InjOn (tag j) (↑(nodes j) : Set ι) ∧
            (∀ t < (2 : ℕ) ^ j, ∀ i : Fin k, (sample j t i) ^ 2 ≤ 1) ∧
            (∀ i ∈ nodes j, (tag j i).1 = level j i ∧
              (tag j i).2 < rows (tag j i).1 ∧
              energy j i ≤ E (tag j i).1 (tag j i).2)) →
          (∀ j : ℕ, J ≤ j → j ≤ S →
            let e (i : ι) : ℕ := s j (level j i)
            let b (i : ι) : ℕ := arity (e i)
            let L (i : ι) : ℕ := 2 ^ e i
            let debit (i : ι) : ℝ := ((b i * L i : ℕ) : ℝ)
            let h (i : ι) : ℕ := (tag j i).1
            let q (i : ι) : ℕ := (tag j i).2
            let w (l : ℕ) : ℕ := 2 ^ s j l
            let m (i : ι) : ℕ := w (h i + 1)
            let d (i : ι) (a : ℕ) (u : Fin k) : ℝ :=
              (Finset.range (m i)).sum (fun t =>
                sample j ((q i * arity (s j (h i)) + a) * m i + t) u)
            let B (i : ι) : ℕ := arity (s j (h i))
            let μ (i : ι) (u : Fin k) : ℝ :=
              (Finset.range (B i)).sum (fun a => d i a u) / (B i : ℝ)
            let E (i : ι) : ℝ :=
              ((Finset.range (B i)).sum (fun a =>
                (Finset.univ : Finset (Fin k)).sum (fun u => (d i a u - μ i u) ^ 2))) /
                  (m i : ℝ)
            (∀ i ∈ nodes j, failed j i = true →
              energy j i = E i ∧ ∃ (r : ℕ) (u : Fin k), 2 ≤ r ∧ r < B i ∧
                (m i : ℝ) < |(Finset.range r).sum (fun a => d i a u) - (r : ℝ) * d i 0 u|) ∧
            (cost j : ℝ) ≤ Λ₀ *
              (((2 ^ j : ℕ) : ℝ) * ((H j : ℝ) + 2) +
                (nodes j).sum (fun i => if failed j i then debit i else 0))) →
          (Nat.log 2 S : ℝ) * (Finset.range (S + 1)).sum (fun j => (cost j : ℝ)) ≤
            (Nat.log 2 S : ℝ) *
                (Finset.range (S + 1)).sum (fun j => if j < J then (cost j : ℝ) else 0) +
              2 * (Λ₀ * (14 + 256 * (k : ℝ))) * (T : ℝ) * (S : ℝ)) := by
  let s (j : ℕ) : ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ) j (fun _ x => x - decrement x)
  obtain ⟨H, hCert, J, hCut, hBound⟩ := normalizedCanonicalTaggedDyadicPrefix (ι := ι)
  refine ⟨H, hCert, J, hCut, ?_⟩
  intro S T k cost nodes level tag sample failed energy Λ₀ hΛ hT hMember hTagged hGapInvoice
  refine hBound S T k cost nodes level tag sample failed energy Λ₀ hΛ hT hMember hTagged ?_
  intro j hjJ hjS
  have invoice := hGapInvoice j hjJ hjS
  refine ⟨?_, invoice.2⟩
  intro i hi hf
  let h : ℕ := (tag j i).1
  let q : ℕ := (tag j i).2
  let B : ℕ := arity (s j h)
  let m : ℕ := 2 ^ s j (h + 1)
  let d (a : ℕ) (u : Fin k) : ℝ :=
    (Finset.range m).sum (fun t => sample j ((q * B + a) * m + t) u)
  let μ (u : Fin k) : ℝ := (Finset.range B).sum (fun a => d a u) / (B : ℝ)
  let E : ℝ :=
    ((Finset.range B).sum (fun a =>
      (Finset.univ : Finset (Fin k)).sum (fun u => (d a u - μ u) ^ 2))) / (m : ℝ)
  have tagLevel : h = level j i := ((hTagged j hjJ hjS).2.2 i hi).1
  have beforeLast : h < H j := by
    rw [tagLevel]
    exact (hMember j hjJ hjS i hi).1
  have step : s j (h + 1) + decrement (s j h) = s j h :=
    ((hCert j).2.2.2.1 h beforeLast).2
  have exponent : s j h = decrement (s j h) + s j (h + 1) :=
    step.symm.trans (Nat.add_comm (s j (h + 1)) (decrement (s j h)))
  have width : (2 : ℕ) ^ s j h = B * m := calc
    _ = (2 : ℕ) ^ (decrement (s j h) + s j (h + 1)) :=
      congrArg (fun n : ℕ => (2 : ℕ) ^ n) exponent
    _ = _ := Nat.pow_add 2 (decrement (s j h)) (s j (h + 1))
  have sameArity : arity (s j (level j i)) = B :=
    congrArg (fun l : ℕ => arity (s j l)) tagLevel.symm
  have sameWidth : (2 : ℕ) ^ s j (level j i) = B * m :=
    (congrArg (fun l : ℕ => (2 : ℕ) ^ s j l) tagLevel.symm).trans width
  obtain ⟨hEq, r, u, hr, hrB, hGap⟩ := invoice.1 i hi hf
  have namedEnergy : energy j i = E := hEq
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (Nat.succ_pos 1))
  have strictBound : (B : ℝ) ^ 2 * (m : ℝ) < (B : ℝ) ^ 4 * E :=
    TwoTapes.childFirstPrefixGap B r k (m : ℝ) d u hm
      (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hr) hrB hGap
  have castDebit : ((B * (B * m) : ℕ) : ℝ) = (B : ℝ) ^ 2 * (m : ℝ) := by
    simp only [Nat.cast_mul, pow_two, mul_assoc]
  change ((arity (s j (level j i)) * 2 ^ s j (level j i) : ℕ) : ℝ) ≤
    ((arity (s j (level j i)) ^ 4 : ℕ) : ℝ) * energy j i
  rw [sameArity, sameWidth, castDebit, namedEnergy]
  have hPower : ((B ^ 4 : ℕ) : ℝ) = (B : ℝ) ^ 4 := Nat.cast_pow B 4
  rw [hPower]
  exact le_of_lt strictBound

end TwoTapes.Schedule
