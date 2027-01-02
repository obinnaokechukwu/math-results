/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/- Statement heads adapted from FormalConjectures/ErdosProblems/1189.lean
   at last-file commit 4888f1467af0660082df51a44b7b6254f681ac4f;
   no registry attributes or placeholder answers are imported.
   The exact extrema answer and the proofs here use the manuscript's
   finite recurrence and classification. -/
module
public import Erdos1189.OfficialCompatibility
public import Erdos1189.AreaThresholdSums
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter Asymptotics
open scoped BigOperators Topology

theorem official_tau_eq : bbmstTau=areaTau := by
  unfold bbmstTau areaTau
  congr 1
  funext t
  unfold segmentGain
  rw [Nat.cast_add,Nat.cast_one]
  have h : (t:ℝ)+1≠0:=by positivity
  rw [show (t:ℝ)+2=((t:ℝ)+1)+1 by ring,add_div,div_self h]

noncomputable def erdos_1189.parts.i.answer : ℕ → ℝ :=
  fun k => (4*Real.sqrt bbmstTau/3) * (k:ℝ)^(3/2:ℝ) / Real.sqrt (Real.log (k:ℝ))

noncomputable def erdos_1189.parts.ii.answer : ℕ → ℕ × ℕ :=
  fun k => (enumeratedm k,3*2^(k-3))

/-- The official exact minimum/maximum question, with the actual finite
recurrence for the minimum and the closed formula for the maximum. -/
theorem erdos_1189.parts.ii (k : ℕ)
    (hk : ∃ M : Finset ℕ, IsIrreducibleCoveringSet M ∧ M.card = k) :
    IsLeast (largestModulus k) (erdos_1189.parts.ii.answer k).1 ∧
      IsGreatest (largestModulus k) (erdos_1189.parts.ii.answer k).2 := by
  obtain ⟨M,hM,hcard⟩:=hk
  have hk5 : 5≤k := hcard ▸ irreducible_size_ge_five M ((official_irreducible_iff M).mp hM)
  obtain ⟨⟨S,hS,hSc,heS⟩,hlo⟩:=enumeratedm_spec k hk5
  obtain ⟨⟨T,hT,hTc,heT⟩,hhi⟩:=enumeratedM_spec k hk5
  have hMax := enumeratedM_exact k hk5
  rw [official_largest_eq]
  change IsLeast (((irreducibleRoster k).image modulusMaximum):Set ℕ) (enumeratedm k) ∧
    IsGreatest (((irreducibleRoster k).image modulusMaximum):Set ℕ) (3*2^(k-3))
  rw [←hMax]
  constructor
  · refine ⟨Finset.mem_image.mpr ⟨S,(irreducibleRoster_spec k S).mpr ⟨hS,hSc⟩,heS⟩,?_⟩
    intro n hn
    obtain ⟨U,hU,he⟩:=Finset.mem_image.mp hn
    obtain ⟨hUI,hUc⟩:=(irreducibleRoster_spec k U).mp hU
    exact he ▸ hlo U hUI hUc
  · refine ⟨Finset.mem_image.mpr ⟨T,(irreducibleRoster_spec k T).mpr ⟨hT,hTc⟩,heT⟩,?_⟩
    intro n hn
    obtain ⟨U,hU,he⟩:=Finset.mem_image.mp hn
    obtain ⟨hUI,hUc⟩:=(irreducibleRoster_spec k U).mp hU
    exact he ▸ hhi U hUI hUc

noncomputable def erdos_1189.parts.iii.answer : ℕ → ℝ :=
  fun k => Real.log (k:ℝ)

/-- The official divisor question; Sun's answer recovered using the
manuscript's two-prime classification. -/
theorem erdos_1189.parts.iv :
    {n : ℕ | IsIrreducibleCoveringSet (n.divisors.filter (1 < ·))}.Infinite := by
  have he : {n : ℕ | IsIrreducibleCoveringSet (n.divisors.filter (1 < ·))} =
      {n : ℕ | Irreducible (nontrivialDivisors n)} := by
    ext n
    simp only [Set.mem_ofPred_eq,official_divisors_eq,official_irreducible_iff]
  rw [he]
  exact infinite_irreducible_divisor_family

end Erdos1189
