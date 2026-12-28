module

public import DoubleCritical.SampleAvoidanceBridge

/-! Preserve the exact designated witnesses and sampled block bits when
selecting one common good sample. The hypotheses and five finite
inequalities are exactly those of sample_with_all_conditions.
This only exposes identities of the objects already constructed. -/

@[expose] public section
namespace DoubleCritical.SpecialForms

open IncidencePlane

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (hc : Fintype.card E = 2 * half) (hroom : (6*d+3)*3*q ≤ half)
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1 ≤ d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C, ∀ x∈S, ∀ y∈S, x≠y → G.Adj x y)

/-- The very sample used by all five estimates, its exact conditions,
the actual bit assignment and the deterministic separators. -/
theorem sample_with_all_conditions_exact_realization
    (hd4 : 4 ≤ d) (hp : 2 ≤ (3^(d-1))) (hmin : 1 ≤ h) (hpos : h < (3^(d-1)))
    (hM : M.card ≤ h) (hparam : 2*h ≤ 10*(3^(d-1)) ∧ 200+h < q)
    (small : ∀ i : Fin 5,
      16 * (badSets hc hroom A hd G hclique i).card ≤ Fintype.card (PhaseSamples A)) :
    ∃ ω : PhaseSamples A,
      ∃ H : (sampleGraph A hc hroom hd G hclique ω).Conditions (3^(d-1)) (9*(3^(d-1))) q h,
      ∃ T : (sampleGraph A hc hroom hd G hclique ω).Types H,
      ∃ _S : (sampleGraph A hc hroom hd G hclique ω).Separators H,
        H.witness = sampleWitnesses A hc hroom hd ω ∧ T.blockType = ω.2.2 := by
  classical
  let _ : Nonempty (PhaseSamples A) := phase_samples_nonempty A
  obtain ⟨ω,good⟩ := FiniteAvoidance.five_small_bad_sets
    (badSets hc hroom A hd G hclique) small
  obtain ⟨H,hW⟩ := sample_conditions_exact_witness hc hroom A hd G hclique ω hM hparam good
  have htype : ¬badType hc hroom A hd ω :=
    not_bad_of_not_mem hc hroom A hd G hclique ω 0 (good 0)
  let T : (sampleGraph A hc hroom hd G hclique ω).Types H := {
    blockType := ω.2.2
    witnessesBoth := by
      intro π b i
      rw [hW]
      change 2 ≤ ((sampleWitnesses A hc hroom hd ω π b).filter (fun x => sampleType A ω x = i)).card
      by_contra hn
      exact htype ⟨π,b,i,by omega⟩
    eachVertexSpecial := by
      intro v
      obtain ⟨π,_,_,hv,_⟩ := A.special_twice hd4 v
      exact ⟨π,hv⟩
    specialAtLeastTwo := hp }
  let S : (sampleGraph A hc hroom hd G hclique ω).Separators H :=
    A.toSeparators G hclique
      (packedBijections A (permutedPalettes hc hroom ω.1)
        (chosenBijections A hc hroom hd ω)) hd4 hmin hpos H
  exact ⟨ω,H,T,S,hW,rfl⟩

end DoubleCritical.SpecialForms
