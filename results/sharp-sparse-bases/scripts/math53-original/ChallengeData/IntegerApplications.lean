module
public import ChallengeData.IntegerCritical
public import ChallengeData.SolvedGridParameters
public import ChallengeData.WeightedUpper

@[expose] public section

open Filter Topology Real

open scoped BigOperators

namespace SharpSparseBases

open WeightedAsymptotic

theorem solvedBoxUpper_actual (d : ℕ) : SolvedBoxUpper d := by
  sorry

theorem prime_application {e : ℕ} (N : ℕ→ℕ) (A : ℕ→Finset ℕ)
    (hN : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop)
    (hA : ∀ᶠ n in atTop,∀ a∈A n,2*(e+1)≤a ∧ a≤N n)
    (hm : ∀ᶠ n in atTop,0<(A n).card)
    (hu : Tendsto (fun n ↦ primeSparseU (e+2) (N n) (A n).card) atTop atTop)
    (hus : Tendsto (fun n ↦ primeSparseU (e+2) (N n) (A n).card/log (N n:ℝ)) atTop (𝓝 0)) :
    ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ P D : Finset ℕ,
      (∀ p∈P,p.Prime) ∧ PrimeShiftCovers (e+1) (↑(A n)) (↑P) (↑D) ∧
      ((P.card:ℝ)+D.card)≤(1+δ)*sparseScale (e+2) (N n) (A n).card ∧
      (D.card:ℝ)≤δ*sparseScale (e+2) (N n) (A n).card := by
  sorry

theorem thin_envelope_iff {e : ℕ} (f : ℕ→ℝ) (hf : Monotone f) (hf0 : ∀ n,0≤f n) :
    EnvelopeLittleO f (fun n ↦ rootScale (e+2) n*log n) ↔
    ∀ A : Set ℕ, (∀ a∈A,0<a) → (∀ n,(countUpTo A n:ℝ)≤f n) →
      ∃ B : Set ℕ, NatBasisCovers (e+2) A B ∧ CountLittleO B (rootScale (e+2)) := by
  sorry

theorem thin_envelope_sufficient {e : ℕ}
    (f : ℕ→ℝ) (hf : EnvelopeLittleO f (fun n ↦ rootScale (e+2) n*log n))
    (A : Set ℕ) (hApos : ∀ a∈A,0<a) (hAf : ∀ n,(countUpTo A n:ℝ)≤f n) :
    ∃ B : Set ℕ, NatBasisCovers (e+2) A B ∧ CountLittleO B (rootScale (e+2)) ∧
      ∃ K : ℕ,∀ a∈A,K<a → ∃ t : Fin (e+1)→ℕ,(∀ i,(t i).Prime ∧ t i∈B) ∧
        ∃ y∈B,(∑ i,t i)+y=a := by
  sorry

theorem critical_integer_constant :
    ∀ δ : ℝ,0<δ → ∀ᶠ N : ℕ in atTop,
      (∀ A : Finset ℕ, (∀ a∈A,1≤a ∧ a≤N) → A.card=criticalTargets 2 N →
        ∃ B : Finset ℤ,IntBasisCovers 2 (↑(A.image Int.ofNat)) (↑B) ∧
          (B.card:ℝ)≤(4+δ)*criticalIntegerScale N) ∧
      (∃ A : Finset ℤ,A.card=criticalTargets 2 N ∧ (∀ a∈A,1≤a ∧ a≤(N:ℤ)) ∧
        ∀ B : Finset ℤ,IntBasisCovers 2 (↑A) (↑B) →
          (4-δ)*criticalIntegerScale N<(B.card:ℝ)) := by
  sorry

theorem prime_application_typical_lower {e : ℕ} {ε : ℝ} (he0 : 0<ε) (he1 : ε<1)
    (N m : ℕ→ℕ)
    (hN : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop)
    (hm : ∀ᶠ n in atTop,0<m n)
    (hu : Tendsto (fun n ↦ primeSparseU (e+2) (N n) (m n)) atTop atTop)
    (hus : Tendsto (fun n ↦ primeSparseU (e+2) (N n) (m n)/log (N n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ uniformProbability (Fin (N n-2*(e+1)+1)) (m n)
      (fun S ↦ ∃ B : Finset ℤ,
        (B.card:ℝ)≤(1-ε)*sparseScale (e+2) (N n) (m n) ∧
        IntBasisCovers (e+2) (↑(windowIntegers (2*(e+1)) (N n-2*(e+1)+1) S)) (↑B)))
      atTop (𝓝 0) := by
  sorry

end SharpSparseBases

