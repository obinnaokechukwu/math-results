module

public import DoubleCritical.PhaseSampleSpace
public import DoubleCritical.IndependentExposure

@[expose] public section
namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.FiniteExposure

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h)
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable (hd : 1≤d)

/-- A special vertex has no ordinary bin name. For an ordinary vertex,
the name is exactly the transported fixed bijection after its actual
local permutation. -/
noncomputable def diffuseNameAt (σ : GroupSamples E m d)
    (π : Phases (Block E m) d) (v : Vertices (Block E m) d)
    (θ : Equiv.Perm (ordinarySet A π v.1)) : Option (BinName (3^(d-1))) := by
  classical
  exact if hv : v.2∈ordinarySet A π v.1 then
    some ((baseBijections A hc hroom hd σ π v.1)
      (θ ⟨v.2,hv⟩)).val else none

variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

theorem diffuseNameAt_bin (ω : PhaseSamples A)
    (π : Phases (Block E m) d) (v : Vertices (Block E m) d)
    (n : BinName (3^(d-1))) :
    diffuseNameAt A hc hroom hd ω.1 π v (ω.2.1 π v.1)=some n ↔
      v∈(sampleGraph A hc hroom hd G hclique ω).bin π n := by
  classical
  change _ ↔ v∈packedBin A (permutedPalettes hc hroom ω.1)
    (chosenBijections A hc hroom hd ω) π n
  rw [mem_packedBin]
  by_cases hv : v.2∈ordinarySet A π v.1
  · constructor
    · intro he
      unfold diffuseNameAt at he
      rw [dite_eq_left hv] at he
      exact ⟨⟨v.2,hv⟩,rfl,Option.some.inj he⟩
    · rintro ⟨x,hx,he⟩
      have e : x=⟨v.2,hv⟩ := Subtype.ext hx
      subst x
      unfold diffuseNameAt
      rw [dite_eq_left hv]
      exact congrArg some he
  · constructor
    · intro he
      unfold diffuseNameAt at he
      rw [dite_eq_right hv] at he
      cases he
    · rintro ⟨x,hx,_⟩
      exact (hv (hx ▸ x.property)).elim

/-- Pull back the fixed earlier name list through the actual fixed base
bijection. Its size cannot exceed the earlier name list's size. -/
noncomputable def diffuseNamePreimage (σ : GroupSamples E m d)
    (π : Phases (Block E m) d) (b : Block E m)
    (U : Finset (BinName (3^(d-1)))) : Finset (ordinarySet A π b) := by
  classical
  exact Finset.univ.filter (fun y => (baseBijections A hc hroom hd σ π b y).val∈U)

theorem diffuseNamePreimage_card_le (σ : GroupSamples E m d)
    (π : Phases (Block E m) d) (b : Block E m)
    (U : Finset (BinName (3^(d-1)))) :
    (diffuseNamePreimage A hc hroom hd σ π b U).card≤U.card := by
  classical
  let f : (diffuseNamePreimage A hc hroom hd σ π b U) → U :=
    fun y => ⟨(baseBijections A hc hroom hd σ π b y.val).val,
      (Finset.mem_filter.mp y.property).2⟩
  apply Finset.card_le_card_of_injective (f:=f)
  intro x y he
  apply Subtype.ext
  apply (baseBijections A hc hroom hd σ π b).injective
  apply Subtype.ext
  have hv := congrArg (fun z : U => z.val) he
  exact hv

/-- Exact event that a single current position shares any of the names
of previous vertices in this phase. Special positions contribute nothing. -/
noncomputable def diffuseLocalMatch (σ : GroupSamples E m d)
    (π : Phases (Block E m) d) (v : Vertices (Block E m) d)
    (U : Finset (BinName (3^(d-1)))) :
    Finset (Equiv.Perm (ordinarySet A π v.1)) := by
  classical
  exact Finset.univ.filter (fun θ => ∃ n∈U,
    diffuseNameAt A hc hroom hd σ π v θ=some n)

/-- Exact identity for an ordinary current position, independent of the cardinal estimate. -/
theorem diffuseLocalMatch_eq_permLanding_of_mem (σ : GroupSamples E m d)
    (π : Phases (Block E m) d) (v : Vertices (Block E m) d)
    (U : Finset (BinName (3^(d-1)))) (hv : v.2∈ordinarySet A π v.1)
    (f : Fin 1 ↪ ordinarySet A π v.1)
    (hf : ∀ j : Fin 1, f j = ⟨v.2,hv⟩) :
    diffuseLocalMatch A hc hroom hd σ π v U =
      permLanding f (diffuseNamePreimage A hc hroom hd σ π v.1 U) := by
  classical
  have hName : ∀ θ : Equiv.Perm (ordinarySet A π v.1),
      diffuseNameAt A hc hroom hd σ π v θ =
        some ((baseBijections A hc hroom hd σ π v.1 (θ ⟨v.2,hv⟩)).val) := by
    intro θ
    unfold diffuseNameAt
    rw [dite_eq_left hv]
  have hMem : ∀ y : ordinarySet A π v.1,
      y ∈ diffuseNamePreimage A hc hroom hd σ π v.1 U ↔
        (baseBijections A hc hroom hd σ π v.1 y).val ∈ U := by
    intro y
    simp only [diffuseNamePreimage, Finset.mem_filter, Finset.mem_univ, true_and]
  apply Finset.ext
  intro θ
  simp only [diffuseLocalMatch, permLanding, Finset.mem_filter, Finset.mem_univ,
    true_and, hName, Option.some.injEq, hf, hMem]
  constructor
  · rintro ⟨n, hn, he⟩ _
    exact he.symm ▸ hn
  · intro hθ
    exact ⟨_, hθ 0, rfl⟩

/-- A special position cannot contribute an ordinary name. -/
theorem diffuseLocalMatch_eq_empty_of_notMem (σ : GroupSamples E m d)
    (π : Phases (Block E m) d) (v : Vertices (Block E m) d)
    (U : Finset (BinName (3^(d-1)))) (hv : v.2∉ordinarySet A π v.1) :
    diffuseLocalMatch A hc hroom hd σ π v U=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro θ ht
  simp only [diffuseLocalMatch, Finset.mem_filter, Finset.mem_univ, true_and] at ht
  obtain ⟨n, _, hn⟩ := ht
  unfold diffuseNameAt at hn
  rw [dite_eq_right hv] at hn
  cases hn

/-- Transport the already established one-position bound without unfolding the
special-form sample or equating distinct enumeration instances definitionally. -/
theorem diffuseLocalMatch_transport {X : Type*} [Fintype X]
    (pinst : Fintype (Equiv.Perm X)) (s : Finset (Equiv.Perm X))
    (f : Fin 1 ↪ X) (T : Finset X) (a i : ℕ)
    (he : s = permLanding f T) (hdom : a ≤ Fintype.card X) (hT : T.card ≤ i) :
    s.card*a ≤ @Fintype.card (Equiv.Perm X) pinst*i := by
  let qinst : Fintype (Equiv.Perm X) := @Equiv.instFintype X X
    (fun x y => Classical.propDecidable (x = y))
    (fun x y => Classical.propDecidable (x = y))
    (inferInstance : Fintype X) (inferInstance : Fintype X)
  have hcard := @Fintype.card_congr (Equiv.Perm X) (Equiv.Perm X)
    qinst pinst (Equiv.refl _)
  have hb := raw_one_position_bound f T a i hdom hT
  change (permLanding f T).card*a ≤ @Fintype.card (Equiv.Perm X) qinst*i at hb
  rw [← he, hcard] at hb
  exact hb

/-- Local denominator 2p, target numerator at most i≤200 names. The
ordinary domain may have cardinal 2p (root) or 3p (nonroot), and missing
names in the actual palette reduce the count. -/
theorem diffuseLocalMatch_ratio (σ : GroupSamples E m d)
    (π : Phases (Block E m) d) (v : Vertices (Block E m) d)
    (U : Finset (BinName (3^(d-1)))) (i : ℕ) (hU : U.card ≤ i) :
    (diffuseLocalMatch A hc hroom hd σ π v U).card*(2*3^(d-1)) ≤
      Fintype.card (Equiv.Perm (ordinarySet A π v.1))*i := by
  let pinst : Fintype (Equiv.Perm (ordinarySet A π v.1)) := inferInstance
  classical
  by_cases hv : v.2∈ordinarySet A π v.1
  · let x : ordinarySet A π v.1 := ⟨v.2,hv⟩
    let f : Fin 1 ↪ ordinarySet A π v.1 :=
      ⟨fun _=>x,fun j k _=>Subsingleton.elim j k⟩
    have hf : ∀ j : Fin 1, f j = ⟨v.2,hv⟩ := fun _ => rfl
    have hT := (diffuseNamePreimage_card_le A hc hroom hd σ π v.1 U).trans hU
    have hdom : 2*3^(d-1) ≤ Fintype.card (ordinarySet A π v.1) := by
      rw [Fintype.card_coe,ordinary_card A hd]
      split <;> omega
    have he := diffuseLocalMatch_eq_permLanding_of_mem A hc hroom hd σ π v U hv f hf
    exact diffuseLocalMatch_transport pinst (diffuseLocalMatch A hc hroom hd σ π v U)
      f (diffuseNamePreimage A hc hroom hd σ π v.1 U) (2*3^(d-1)) i he hdom hT
  · rw [diffuseLocalMatch_eq_empty_of_notMem A hc hroom hd σ π v U hv,
      Finset.card_empty, Nat.zero_mul]
    exact Nat.zero_le _

end DoubleCritical.SpecialForms
