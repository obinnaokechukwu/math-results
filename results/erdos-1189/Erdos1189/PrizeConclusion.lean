module
public import Erdos1189.OfficialPartI
public import Erdos1189.OfficialPartIII
public import Erdos1189.CutoffReciprocalSpec
public import Erdos1189.MaximumConclusion

@[expose] public section
namespace Erdos1189
open Filter Asymptotics
open scoped Topology BigOperators

/-- The sharper actual count equivalent, transferred from the literal
upstream count and exact identity of constants. -/
theorem enumeratedI_log_equivalent :
    (fun k : ℕ => Real.log (enumeratedI k:ℝ)) ~[atTop]
      (fun k : ℕ => (4*Real.sqrt areaTau/3)*(k:ℝ)^(3/2:ℝ)/Real.sqrt (Real.log (k:ℝ))) := by
  have hAns : erdos_1189.parts.i.answer =
      (fun k : ℕ => (4*Real.sqrt areaTau/3)*(k:ℝ)^(3/2:ℝ)/Real.sqrt (Real.log (k:ℝ))) := by
    funext k
    change (4*Real.sqrt bbmstTau/3)*(k:ℝ)^(3/2:ℝ)/Real.sqrt (Real.log (k:ℝ)) = _
    rw [official_tau_eq]
  simpa only [official_count_eq,hAns] using erdos_1189.parts.i

/-- Erdős Problem 1189: the four exact primary questions, plus the
paper's sharp count, minimum and reciprocal constants, exact recurrence,
equality family count, and simultaneous bounded-moduli construction.
All conclusions are about actual finite sets with arbitrary reassignment
after deleting any row. No unproved construction or asymptotic is a premise. -/
theorem erdos_1189 :
    -- The four literal upstream statement heads.
    ((fun k : ℕ => Real.log (irreducibleCount k:ℝ))
      ~[atTop] erdos_1189.parts.i.answer) ∧
    (∀ k : ℕ, (∃ M : Finset ℕ, IsIrreducibleCoveringSet M ∧ M.card=k) →
      IsLeast (largestModulus k) (erdos_1189.parts.ii.answer k).1 ∧
      IsGreatest (largestModulus k) (erdos_1189.parts.ii.answer k).2) ∧
    (maxReciprocalSum =Θ[atTop] erdos_1189.parts.iii.answer) ∧
    ({n : ℕ | IsIrreducibleCoveringSet (n.divisors.filter (1 < ·))}.Infinite) ∧
    (maxReciprocalSum ~[atTop] (fun k : ℕ => (3/2-Real.log 2)*Real.log (k:ℝ))) ∧
    -- 1. Exact enumeration and asymptotic growth of the number of sets.
    (∀ k : ℕ, ∀ S : Finset ℕ,
      S ∈ irreducibleRoster k ↔ Irreducible S ∧ S.card = k) ∧
    (∀ V : Finset ℕ, ValidModuli V → ∀ S : Finset ℕ,
      S ∈ recurrenceModuli V ↔ S ⊆ V ∧ Irreducible S) ∧
    (∀ V : Finset ℕ, ValidModuli V → ∀ S ∈ recurrenceModuli V,
      ∃ a : ℕ → ℤ, Covers S a) ∧
    (∀ k : ℕ,
      enumeratedI k = (∑ e ∈ (qPolynomial k).support, qPolynomial k e) ∧
      enumeratedm k = minOrZero ((qPolynomial k).support.image Prod.fst) ∧
      enumeratedM k = maxOrZero ((qPolynomial k).support.image Prod.fst) ∧
      enumeratedR k = maxOrZero ((qPolynomial k).support.image Prod.snd)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
      |Real.log (enumeratedI k : ℝ) - primeArea (k : ℝ)| ≤
        C * (k : ℝ) * Real.log (k : ℝ)) ∧
    (primeArea ~[atTop]
      (fun s : ℝ => (4 * Real.sqrt areaTau / 3) *
        s ^ (3/2 : ℝ) / Real.sqrt (Real.log s))) ∧
    ((fun k : ℕ => Real.log (enumeratedI k : ℝ)) ~[atTop]
      (fun k : ℕ => (4 * Real.sqrt areaTau / 3) *
        (k : ℝ) ^ (3/2 : ℝ) / Real.sqrt (Real.log (k : ℝ)))) ∧
    -- 2. Least and greatest possible largest modulus, and all equality cases.
    (∀ S : Finset ℕ, Coverable S → 5 ≤ S.card) ∧
    (∀ k : ℕ, 5 ≤ k → enumeratedM k = 3 * 2^(k-3)) ∧
    (∀ k : ℕ, 5 ≤ k →
      ((maximumSets k).card : ℤ) = 2^(k-3) - (k : ℤ) + 2) ∧
    (∀ k : ℕ, 5 ≤ k → ∀ S : Finset ℕ, S ∈ maximumSets k ↔
      Irreducible S ∧ S.card = k ∧ modulusMaximum S = enumeratedM k) ∧
    ((fun k : ℕ => (enumeratedm k : ℝ)) ~[atTop]
      (fun k : ℕ => (k : ℝ) / (1 - Real.log 2))) ∧
    -- 3. The divisor question.
    Set.Infinite {N : ℕ | Irreducible (nontrivialDivisors N)} ∧
    -- 4. The sharp reciprocal maximum at fixed size.
    ((fun k : ℕ => (enumeratedR k : ℝ)) ~[atTop]
      (fun k : ℕ => (3/2 - Real.log 2) * Real.log (k : ℝ))) ∧
    -- All extrema actually attained, and bounds universally over true sets.
    (∀ k : ℕ, 5 ≤ k →
      (∃ S, Irreducible S ∧ S.card = k ∧
        modulusMaximum S = enumeratedm k) ∧
      (∀ S, Irreducible S → S.card = k →
        enumeratedm k ≤ modulusMaximum S) ∧
      (∃ S, Irreducible S ∧ S.card = k ∧
        modulusMaximum S = enumeratedM k) ∧
      (∀ S, Irreducible S → S.card = k →
        modulusMaximum S ≤ enumeratedM k) ∧
      (∃ S, Irreducible S ∧ S.card = k ∧
        reciprocalWeight S = enumeratedR k) ∧
      (∀ S, Irreducible S → S.card = k →
        reciprocalWeight S ≤ enumeratedR k)) ∧
    -- Stronger simultaneous manuscript conclusion, including the cutoff.
    ((fun x : ℕ => (enumeratedCutoffR x : ℝ)) ~[atTop]
      (fun x : ℕ => (3/2 - Real.log 2) * Real.log (x : ℝ))) ∧
    (∀ ε : ℝ, 0 < ε → ε < (1 - Real.log 2)/2 →
      ∀ᶠ x : ℕ in atTop, ∀ k : ℕ,
        ε * (x : ℝ) ≤ (k : ℝ) →
        (k : ℝ) ≤ (1 - Real.log 2 - ε) * (x : ℝ) →
        ∃ S : Finset ℕ, Irreducible S ∧ S.card = k ∧
          modulusMaximum S ≤ x ∧
          (3/2 - Real.log 2 - ε) * Real.log (x : ℝ) ≤
            (reciprocalWeight S : ℝ)) := by
  refine ⟨erdos_1189.parts.i, erdos_1189.parts.ii, erdos_1189.parts.iii,
    erdos_1189.parts.iv, official_sharp_reciprocal,
    irreducibleRoster_spec, recurrenceModuli_spec, recurrenceModuli_witness,
    exact_polynomial_readback, area_count_error, primeArea_asymptotic,
    enumeratedI_log_equivalent, no_small_covering_set, enumeratedM_exact,
    (fun k hk => (maximum_theorem k hk).2.2.1), maximumSets_exact,
    main_minimum_equivalent dense_construction, infinite_irreducible_divisor_family,
    main_reciprocal_equivalent dense_construction, ?_,
    main_cutoff_equivalent dense_construction, ?_⟩
  · intro k hk
    obtain ⟨hm,hm'⟩ := enumeratedm_spec k hk
    obtain ⟨hM,hM'⟩ := enumeratedM_spec k hk
    obtain ⟨hR,hR'⟩ := enumeratedR_spec k hk
    exact ⟨hm,hm',hM,hM',hR,hR'⟩
  · intro ε he he'
    filter_upwards [dense_construction ε he he'] with x hx
    intro k hlo hhi
    obtain ⟨S,hS,hCard,hCut,hWeight⟩ := hx k hlo hhi
    exact ⟨S,hS,hCard,(modulusMaximum_le_iff S x).mpr hCut,hWeight⟩

end Erdos1189
