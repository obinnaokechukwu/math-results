module

public import DoubleCritical.PhaseSampleSpace
public import Mathlib.Logic.Equiv.Fintype

/-! # §6.5, exact representative reduction and extension law.
Choose one point block in each incidence copy. Once all local
permutations are fixed, extend the fixed representative label injection
to a permutation of all s names (also filling the root's special
vertices). Precomposition with that extension is a bijection on the
full name-permutation product. No probabilistic assumption is added.
Extended coverage only increases, so an original coverage failure
implies a failure in the new representative experiment. -/

@[expose] public section
namespace DoubleCritical.SpecialForms

open IncidencePlane
universe u
section RepresentativePrelude
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)
local notation "P" => Phases (Block E m) d
local notation "B" => BinName (3^(d-1))

/-- The chosen point block has precisely the requested copy index. -/
def representative (c : Fin m) : Block E m := (c,Sum.inl (0,0))

omit [Fintype E] [DecidableEq E] in
theorem representative_copy (c : Fin m) : (representative (E:=E) c).1=c := rfl

end RepresentativePrelude

noncomputable def wordPosition {d : ℕ} (hd : 1≤d) : TernaryWord d ↪ BinName (3^(d-1)) := by
  have hw : Fintype.card (TernaryWord d)=3*3^(d-1) := by
    rw [Fintype.card_fun,Fintype.card_fin,ternary_card,← pow_succ']
    congr 1
    omega
  exact Classical.choice (Function.Embedding.nonempty_of_card_le
    (α:=TernaryWord d) (β:=BinName (3^(d-1))) (by
      rw [hw,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
      omega))

variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)
local notation "P" => Phases (Block E m) d
local notation "B" => BinName (3^(d-1))

/-- The fixed initial label after the already exposed local permutation. -/
noncomputable def repInitial (l : LocalSamples A) (π : P) (c : Fin m) :
    ordinarySet A π (representative c) ↪ B :=
  (l π (representative c)).toEmbedding.trans
    ((initialBijections A hc hroom hd π (representative c)).toEmbedding.trans
      (Function.Embedding.subtype _))

noncomputable def repPosition (hd : 1≤d) (π : P) (c : Fin m) :
    ordinarySet A π (representative c) ↪ B :=
  (Function.Embedding.subtype (fun x : TernaryWord d => x ∈ ordinarySet A π (representative c))).trans (wordPosition (d:=d) hd)

noncomputable def repExtension (hd : 1≤d) (l : LocalSamples A) (π : P) (c : Fin m) : Equiv.Perm B :=
    Classical.choose (Equiv.Perm.exists_extending_pair (α:=ordinarySet A π (representative c)) (β:=B)
      (repPosition (A:=A) (hd:=hd) π c) (repInitial (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) l π c)
      (repPosition (A:=A) (hd:=hd) π c).injective (repInitial (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) l π c).injective)

theorem rep_extension_agrees (l : LocalSamples A) (π : P) (c : Fin m)
    (x : ordinarySet A π (representative c)) :
    repExtension (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) l π c (wordPosition (d:=d) hd x.val) =
      (initialBijections A hc hroom hd π (representative c) (l π (representative c) x)).val :=
  Classical.choose_spec (Equiv.Perm.exists_extending_pair (α:=ordinarySet A π (representative c)) (β:=B)
    (repPosition (A:=A) (hd:=hd) π c) (repInitial (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) l π c)
    (repPosition (A:=A) (hd:=hd) π c).injective (repInitial (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) l π c).injective) x

/-- The full independent permutation experiment survives representative
extension, because each fixed local history gives a literal bijection. -/
noncomputable def coveragePermEquiv (hd : 1≤d) (l : LocalSamples A) :
    GroupSamples E m d ≃ GroupSamples E m d where
  toFun σ := fun π c => (repExtension (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) l π c).trans (σ π c)
  invFun τ := fun π c => (repExtension (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) l π c).symm.trans (τ π c)
  left_inv σ := by
    funext π c
    apply Equiv.ext
    intro x
    change σ π c ((repExtension (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) l π c) ((repExtension (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) l π c).symm x)) = σ π c x
    rw [Equiv.apply_symm_apply]
  right_inv τ := by
    funext π c
    apply Equiv.ext
    intro x
    change τ π c ((repExtension (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) l π c).symm ((repExtension (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) l π c) x)) = τ π c x
    rw [Equiv.symm_apply_apply]

noncomputable def extendedName (hd : 1≤d) (τ : GroupSamples E m d) (π : P) (c : Fin m) (x : TernaryWord d) : B :=
  τ π c (wordPosition (d:=d) hd x)

theorem extended_name_agrees (ω : PhaseSamples A) (π : P) (c : Fin m)
    (x : ordinarySet A π (representative c)) :
    extendedName (hd:=hd) (coveragePermEquiv (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) ω.2.1 ω.1) π c x.val =
      (chosenBijections A hc hroom hd ω π (representative c) x).val := by
  rw [chosen_name_formula]
  change ω.1 π c (repExtension (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) ω.2.1 π c (wordPosition (d:=d) hd x.val)) = _
  rw [rep_extension_agrees]; rfl

variable (I : Finset (P×B))

noncomputable def repUncovered (hd : 1≤d) (I : Finset (P×B)) (τ : GroupSamples E m d) : Finset (Fin m×TernaryWord d) := by
  classical
  exact Finset.univ.filter (fun z=>∀ π : P,(π,extendedName (hd:=hd) τ π z.1 z.2)∉I)

def representativeVertex : (Fin m×TernaryWord d) ↪ Vertices (Block E m) d :=
  ⟨fun z=>(representative z.1,z.2),fun _x _y he=>
    Prod.ext (congrArg (fun v : Vertices (Block E m) d=>v.1.1) he) (congrArg (fun v : Vertices (Block E m) d => v.2) he)⟩

theorem representative_uncovered_subset (I : Finset (P×B)) (ω : PhaseSamples A) :
    (repUncovered (hd:=hd) (I:=I) (coveragePermEquiv (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) ω.2.1 ω.1)).map
      (representativeVertex (E:=E) (m:=m) (d:=d)) ⊆
      Finset.univ \ (sampleGraph A hc hroom hd G hclique ω).unionBins I := by
  classical
  intro v hv
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hv
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro hcovered
  simp only [DoubleCritical.PhaseData.unionBins,Finset.mem_filter,Finset.mem_univ,true_and] at hcovered
  obtain ⟨i,hi,hbin⟩ := hcovered
  change (representative (E:=E) z.1,z.2) ∈
    packedBin A (permutedPalettes hc hroom ω.1) (chosenBijections A hc hroom hd ω) i.1 i.2 at hbin
  obtain ⟨x,hx,hn⟩ := (mem_packedBin A (permutedPalettes hc hroom ω.1)
    (chosenBijections A hc hroom hd ω) i.1 i.2 (representative (E:=E) z.1,z.2)).mp hbin
  change x.val=z.2 at hx
  change (chosenBijections A hc hroom hd ω i.1 (representative (E:=E) z.1) x).val=i.2 at hn
  have he := extended_name_agrees (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) ω i.1 z.1 x
  have hname := he.trans hn
  rw [hx] at hname
  simp only [repUncovered,Finset.mem_filter,Finset.mem_univ,true_and] at hz
  exact hz i.1 (by rw [hname]; exact hi)

theorem representative_uncovered_count (I : Finset (P×B)) (ω : PhaseSamples A) :
    (repUncovered (hd:=hd) (I:=I) (coveragePermEquiv (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) ω.2.1 ω.1)).card≤
      (Finset.univ \ (sampleGraph A hc hroom hd G hclique ω).unionBins I).card := by
  have he := Finset.card_le_card (representative_uncovered_subset (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) (G:=G) (hclique:=hclique) (I:=I) ω)
  simpa only [Finset.card_map] using he

end DoubleCritical.SpecialForms
