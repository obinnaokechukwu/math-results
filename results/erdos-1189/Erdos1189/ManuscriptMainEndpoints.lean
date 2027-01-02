module
public import Erdos1189.MainTransfer
public import Erdos1189.DenseConstructionTheorem
public import Erdos1189.ReciprocalSlackLimits
public import Erdos1189.TightSecondFormula

@[expose] public section
namespace Erdos1189
open Filter
open scoped Topology Asymptotics

/-- Theorem 1.1: all three actual sharp extrema and the stronger
simultaneous construction for every interior size at each cutoff. -/
theorem manuscript_main :
    ((fun k:ℕ=>(enumeratedm k:ℝ)) ~[atTop] (fun k:ℕ=>(k:ℝ)/(1-Real.log 2))) ∧
    ((fun k:ℕ=>(enumeratedR k:ℝ)) ~[atTop] (fun k:ℕ=>(3/2-Real.log 2)*Real.log (k:ℝ))) ∧
    ((fun x:ℕ=>(enumeratedCutoffR x:ℝ)) ~[atTop] (fun x:ℕ=>(3/2-Real.log 2)*Real.log (x:ℝ))) ∧
    DenseConstruction :=
  ⟨main_minimum_equivalent dense_construction,main_reciprocal_equivalent dense_construction,
    main_cutoff_equivalent dense_construction,dense_construction⟩

/-- Proposition 10.1: exact finite relaxation dominance, actual
two-term asymptotic, and the sublogarithmic gap to the true R(k). -/
theorem manuscript_divisor_relaxation :
    (∀ k:ℕ,5≤k→enumeratedR k≤relaxedDivisorValue k) ∧
    (∃ C:ℝ,0≤C∧∀ᶠ k:ℕ in atTop,
      |(relaxedDivisorValue k:ℝ)-((3/2-Real.log 2)*Real.log (k:ℝ)+Real.log (Real.log (k:ℝ))/2)|≤C) ∧
    Tendsto (fun k:ℕ=>((relaxedDivisorValue k:ℝ)-(enumeratedR k:ℝ))/Real.log (k:ℝ)) atTop (𝓝 0) :=
  ⟨enumeratedR_le_relaxed,relaxed_divisor_asymptotic,relaxed_divisor_gap_of_main (main_reciprocal_ratio dense_construction)⟩

/-- Theorem 10.2: first and second expansions of the genuine equality
case maximum, over sets with exact Simpson cost for their own lcm. -/
theorem manuscript_tight_lcm :
    Tendsto (fun k:ℕ=>(enumeratedTightR k:ℝ)-fullPrimeSum (reciprocalScale (k:ℝ))) atTop (𝓝 0) ∧
    (∃ C:ℝ,0≤C∧∀ᶠ k:ℕ in atTop,
      |(enumeratedTightR k:ℝ)-(Real.log (k:ℝ)/2+(1/2+Real.eulerMascheroniConstant)*Real.log (Real.log (k:ℝ)))|≤C) :=
  ⟨tight_reciprocal_first_formula,tight_reciprocal_second_formula⟩

/-- Proposition 10.3: uniform slack bound for every actual irreducible
set, and its consequence for every near-maximal sequence. -/
theorem manuscript_slack :
    (∃ C:ℝ,0≤C∧∀ᶠ k:ℕ in atTop,∀ S:Finset ℕ,Irreducible S→S.card=k→
      (reciprocalWeight S:ℝ)≤Real.log (k:ℝ)/2+(1-Real.log 2)*
        Real.log ((k-primePowerCost (commonPeriod S):ℕ):ℝ)+C*Real.log (Real.log (k:ℝ))) ∧
    (∀ S:ℕ→Finset ℕ,
      (∀ᶠ k in atTop,Irreducible (S k)∧(S k).card=k)→
      Tendsto (fun k:ℕ=>(reciprocalWeight (S k):ℝ)/Real.log (k:ℝ)) atTop (𝓝 (3/2-Real.log 2))→
      Tendsto (fun k:ℕ=>Real.log ((k-primePowerCost (commonPeriod (S k)):ℕ):ℝ)/Real.log (k:ℝ)) atTop (𝓝 1)) :=
  ⟨slack_reciprocal_uniform,slack_near_maximum⟩

end Erdos1189
