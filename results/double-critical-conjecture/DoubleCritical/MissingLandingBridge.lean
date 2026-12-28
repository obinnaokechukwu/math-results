module

public import DoubleCritical.MissingForeignUnion

/-! # §6.6 concrete conditional landing event.
In the varied missing phase, the inverse local bijection maps the fixed
designated position through exactly the freely varied permutation τ.
If J witnesses land in the fixed foreign union, their distinct
designated positions supply a selection of total size at least J.
This is a literal containment in D's without-replacement event, not
an independence assumption for witnesses in the same block. -/

@[expose] public section

namespace DoubleCritical.SpecialForms

open IncidencePlane
open scoped BigOperators

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)
variable (ω : PhaseSamples A) (π : Phases (Block E m) d)
variable (U : Finset (BinName (3^(d-1))))
variable (I : Finset (Phases (Block E m) d×BinName (3^(d-1))))

abbrev MissingPerms := ∀ b : Block E m,Equiv.Perm (ordinarySet A π b)

/-- Complete finite product of every ordinary permutation, with the
same canonical finite-product constructors and stored equality decisions
as the admitted conditional witness estimate. -/
noncomputable local instance missingLandingPermsFintype : Fintype (MissingPerms A π) := by
  classical
  exact @Pi.instFintype (Block E m) (fun b => Equiv.Perm (ordinarySet A π b))
    (fun a b => FiniteExposure.witnessExposurePropDecidable (a = b)) inferInstance
    (fun b => @Equiv.instFintype (ordinarySet A π b) (ordinarySet A π b)
      (fun a c => FiniteExposure.witnessExposurePropDecidable (a = c))
      (fun a c => FiniteExposure.witnessExposurePropDecidable (a = c))
      (Finset.fintypeCoeSort _) (Finset.fintypeCoeSort _))

noncomputable def landedVertex (τ : MissingPerms A π) (t : MissingIndex U q) :
    Vertices (Block E m) d :=
    witnessVertex hc hroom A (variedSample A ω π τ).1
      (chosenBijections A hc hroom hd (variedSample A ω π τ)) π t.1.val t.2

theorem landed_vertex_in_bin (τ : MissingPerms A π) (t : MissingIndex U q) :
    landedVertex hc hroom A hd ω π U τ t∈
      (sampleGraph A hc hroom hd G hclique (variedSample A ω π τ)).bin π t.1.val := by
  have hm : landedVertex hc hroom A hd ω π U τ t∈sampleWitnesses A hc hroom hd (variedSample A ω π τ) π t.1.val :=
    Finset.mem_image.mpr ⟨t.2,Finset.mem_univ _,rfl⟩
  exact sample_witness_subset A hc hroom hd G hclique (variedSample A ω π τ) π t.1.val hm

include G hclique in
theorem landed_vertex_injective (τ : MissingPerms A π) :
    Function.Injective (landedVertex hc hroom A hd ω π U τ) := by
  intro a b he
  let D := sampleGraph A hc hroom hd G hclique (variedSample A ω π τ)
  have hn : a.1=b.1 := by
    apply Subtype.ext
    by_contra hne
    exact Finset.disjoint_left.mp (D.binsDisjoint π a.1.val b.1.val hne)
      (landed_vertex_in_bin hc hroom A hd G hclique ω π U τ a)
      (he.symm ▸ landed_vertex_in_bin hc hroom A hd G hclique ω π U τ b)
  have hb := congrArg Prod.fst he
  have hx : witnessBlock hc hroom ω.1 π a.1.val a.2=witnessBlock hc hroom ω.1 π a.1.val b.2 := by
    have htyped : witnessBlock hc hroom (variedSample A ω π τ).1 π a.1.val a.2 =
        witnessBlock hc hroom (variedSample A ω π τ).1 π a.1.val b.2 := by
      simpa only [landedVertex,witness_vertex_block,← hn] using hb
    change witnessBlock hc hroom ω.1 π a.1.val a.2 =
      witnessBlock hc hroom ω.1 π a.1.val b.2 at htyped
    exact htyped
  exact Prod.ext hn (witness_block_injective hc hroom ω.1 π a.1.val hx)

theorem landed_position_formula (τ : MissingPerms A π) (t : MissingIndex U q) :
    landedVertex hc hroom A hd ω π U τ t=
      ((designatedPosition hc hroom A hd ω.1 π U t).1,
        (τ (designatedPosition hc hroom A hd ω.1 π U t).1 (designatedPosition hc hroom A hd ω.1 π U t).2).val) := by
  classical
  simp [landedVertex,witnessVertex,namedVertex,chosenBijections,variedSample,replace_local_same,
    designatedPosition,designatedBlock]; rfl

/-- The actual missing-witness union is exactly the image of its designated
(name,repetition) index type, with no overcount from shared blocks. -/
theorem witness_union_image (τ : MissingPerms A π) :
    (sampleGraph A hc hroom hd G hclique (variedSample A ω π τ)).unionWitnesses
      (sampleWitnesses A hc hroom hd (variedSample A ω π τ)) π U=
      Finset.univ.image (landedVertex hc hroom A hd ω π U τ) := by
  classical
  ext x
  simp only [PhaseData.unionWitnesses,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  · rintro ⟨n,hn,hx⟩
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hx
    exact ⟨(⟨n,hn⟩,j),he⟩
  · rintro ⟨⟨n,j⟩,rfl⟩
    exact ⟨n.val,n.property,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩

noncomputable def selectedIndices (τ : MissingPerms A π) : Finset (MissingIndex U q) := by
  classical
  exact Finset.univ.filter (fun t=>
    landedVertex hc hroom A hd ω π U τ t∈(sampleGraph A hc hroom hd G hclique ω).unionBins I)

theorem landed_intersection_card (τ : MissingPerms A π) (hne : ∀ i∈I,i.1≠π) :
    (((sampleGraph A hc hroom hd G hclique (variedSample A ω π τ)).unionWitnesses
      (sampleWitnesses A hc hroom hd (variedSample A ω π τ)) π U)∩
      (sampleGraph A hc hroom hd G hclique (variedSample A ω π τ)).unionBins I).card=
      (selectedIndices hc hroom A hd G hclique ω π U I τ).card := by
  classical
  rw [witness_union_image,foreign_union_fixed hc hroom A hd G hclique ω π I τ hne]
  have he : (Finset.univ.image (landedVertex hc hroom A hd ω π U τ))∩
      (sampleGraph A hc hroom hd G hclique ω).unionBins I =
      (selectedIndices hc hroom A hd G hclique ω π U I τ).image (landedVertex hc hroom A hd ω π U τ) := by
    ext x
    constructor
    · intro hx
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).1
      exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_inter.mp hx).2⟩,rfl⟩
    · intro hx
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩,(Finset.mem_filter.mp ht).2⟩
  rw [he,Finset.card_image_of_injective _ (landed_vertex_injective hc hroom A hd G hclique ω π U τ)]

noncomputable def chosenPositions (τ : MissingPerms A π) (b : Block E m) : Finset (ordinarySet A π b) := by
  classical
  exact (positionsInBlock hc hroom A hd ω.1 π U b).filter
    (fun x=>τ b x∈foreignPositions hc hroom A hd G hclique ω π I b)

theorem selected_index_lands (τ : MissingPerms A π) {t : MissingIndex U q}
    (ht : t∈selectedIndices hc hroom A hd G hclique ω π U I τ) :
    (designatedPosition hc hroom A hd ω.1 π U t).2∈
      chosenPositions hc hroom A hd G hclique ω π U I τ (designatedPosition hc hroom A hd ω.1 π U t).1 := by
  classical
  apply Finset.mem_filter.mpr
  constructor
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩⟩
  · have hroot : (designatedPosition hc hroom A hd ω.1 π U t).1≠π.1 :=
      witness_block_ne_root hc hroom ω.1 π t.1.val t.2
    have hland := (Finset.mem_filter.mp ht).2
    rw [landed_position_formula] at hland
    exact (by simpa [foreignPositions,hroot] using hland)

theorem selected_positions_card_ge (τ : MissingPerms A π) :
    (selectedIndices hc hroom A hd G hclique ω π U I τ).card≤
      ∑ b : Block E m,(chosenPositions hc hroom A hd G hclique ω π U I τ b).card := by
  classical
  let T (b : Block E m) := (chosenPositions hc hroom A hd G hclique ω π U I τ b).map (positionTag A π b)
  have hs : (selectedIndices hc hroom A hd G hclique ω π U I τ).image
      (designatedPosition hc hroom A hd ω.1 π U)⊆Finset.univ.biUnion T := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_biUnion.mpr ⟨(designatedPosition hc hroom A hd ω.1 π U t).1,Finset.mem_univ _,
      Finset.mem_map.mpr ⟨(designatedPosition hc hroom A hd ω.1 π U t).2,
        selected_index_lands hc hroom A hd G hclique ω π U I τ ht,Sigma.eta _⟩⟩
  have hcard := (Finset.card_le_card hs).trans (Finset.card_biUnion_le (s:=Finset.univ) (t:=T))
  rw [Finset.card_image_of_injective _ (designated_position_injective hc hroom A hd ω.1 π U)] at hcard
  simpa [T] using hcard

noncomputable def conditionalMissingBad : Finset (MissingPerms A π) := by
  classical
  exact Finset.univ.filter (fun τ =>
    (q-200-h)*U.card≤
      (((sampleGraph A hc hroom hd G hclique (variedSample A ω π τ)).unionWitnesses
        (sampleWitnesses A hc hroom hd (variedSample A ω π τ)) π U)∩
        (sampleGraph A hc hroom hd G hclique (variedSample A ω π τ)).unionBins I).card)

theorem conditional_missing_contained (hne : ∀ i∈I,i.1≠π) :
    conditionalMissingBad hc hroom A hd G hclique ω π U I⊆
      (FiniteExposure.witnessSelections (positionsInBlock hc hroom A hd ω.1 π U) ((q-200-h)*U.card)).biUnion
        (fun S=>FiniteExposure.selectedLanding S (foreignPositions hc hroom A hd G hclique ω π I)) := by
  classical
  intro τ ht
  have hJ := (Finset.mem_filter.mp ht).2
  rw [landed_intersection_card hc hroom A hd G hclique ω π U I τ hne] at hJ
  let S := chosenPositions hc hroom A hd G hclique ω π U I τ
  have hs : S∈FiniteExposure.witnessSelections (positionsInBlock hc hroom A hd ω.1 π U) ((q-200-h)*U.card) := by
    simp only [FiniteExposure.witnessSelections,Finset.mem_filter,Fintype.mem_piFinset,Finset.mem_powerset]
    refine ⟨?_,hJ.trans (selected_positions_card_ge hc hroom A hd G hclique ω π U I τ)⟩
    intro b
    simp only [S,chosenPositions]
    exact Finset.filter_subset _ _
  have hl : τ∈FiniteExposure.selectedLanding S (foreignPositions hc hroom A hd G hclique ω π I) :=
    (FiniteExposure.mem_selectedLanding S _ τ).mpr (fun b x hx=>(Finset.mem_filter.mp hx).2)
  exact Finset.mem_biUnion.mpr ⟨S,hs,hl⟩

/-- Abstract finite transport of the admitted without-replacement count.
The data in the final application are the actual complete missing-phase
permutation space; this helper changes only the enumeration instance. -/
theorem missingLandingAbstractRatioTransport {K : Type*} [Fintype K] {Q : K→Type*}
    [∀ k,Fintype (Q k)] (T V : ∀ k,Finset (Q k)) (d J n : ℕ)
    (F : Fintype (∀ k,Equiv.Perm (Q k)))
    (bad : Finset (∀ k,Equiv.Perm (Q k))) (hd : 0<d)
    (hTV : ∀ k,d*(V k).card≤Fintype.card (Q k))
    (hT : (∑ k,(T k).card)=n)
    (hsub : ∀ τ∈bad,∃ S∈FiniteExposure.witnessSelections T J,
      τ∈FiniteExposure.selectedLanding S V) :
    bad.card*d^J≤2^n*(@Fintype.card (∀ k,Equiv.Perm (Q k)) F) := by
  classical
  let W : Finset (∀ k,Equiv.Perm (Q k)) :=
    @Finset.biUnion (∀ k,Finset (Q k)) (∀ k,Equiv.Perm (Q k))
      (fun f g => FiniteExposure.witnessExposurePropDecidable (f = g))
      (FiniteExposure.witnessSelections T J) (fun S=>FiniteExposure.selectedLanding S V)
  have hc := FiniteExposure.missing_bin_conditioned T V d J hd hTV
  have hcard (dec : DecidableEq (∀ k,Equiv.Perm (Q k))) :
      (@Finset.biUnion (∀ k,Finset (Q k)) (∀ k,Equiv.Perm (Q k)) dec
        (FiniteExposure.witnessSelections T J) (fun S=>FiniteExposure.selectedLanding S V)).card =
        W.card := by
    apply congrArg Finset.card
    apply Finset.ext
    intro τ
    simp only [W,Finset.mem_biUnion]
  have hW : W.card*d^J≤2^(∑ k,(T k).card)*Nat.card (∀ k,Equiv.Perm (Q k)) := by
    rw [hcard] at hc
    simpa only [Fintype.card_eq_nat_card] using hc
  have hb : bad⊆W := by
    intro τ hτ
    simp only [W,Finset.mem_biUnion]
    exact hsub τ hτ
  calc
    _ ≤ W.card*d^J := Nat.mul_le_mul_right (d^J) (Finset.card_le_card hb)
    _ ≤ 2^(∑ k,(T k).card)*Nat.card (∀ k,Equiv.Perm (Q k)) := hW
    _ = 2^n*Nat.card (∀ k,Equiv.Perm (Q k)) :=
      congrArg (fun z : ℕ => 2^z*Nat.card (∀ k,Equiv.Perm (Q k))) hT
    _ = _ := congrArg (fun z : ℕ => 2^n*z)
      (@Fintype.card_eq_nat_card (∀ k,Equiv.Perm (Q k)) F).symm

theorem conditional_missing_ratio (hne : ∀ i∈I,i.1≠π) (hI : I.card≤U.card) (hu : 4*U.card≤3^(d-1)) :
    (conditionalMissingBad hc hroom A hd G hclique ω π U I).card * 12^((q-200-h)*U.card) ≤
      2^(q*U.card)*(@Fintype.card (MissingPerms A π) (missingLandingPermsFintype A π)) := by
  classical
  let T : ∀ b : Block E m, Finset (ordinarySet A π b) :=
    positionsInBlock hc hroom A hd ω.1 π U
  let V : ∀ b : Block E m, Finset (ordinarySet A π b) :=
    foreignPositions hc hroom A hd G hclique ω π I
  let J : ℕ := (q-200-h)*U.card
  refine @missingLandingAbstractRatioTransport (Block E m) inferInstance
    (fun b => ordinarySet A π b) (fun _ => Finset.fintypeCoeSort _)
    T V 12 J (q*U.card) (missingLandingPermsFintype A π)
    (conditionalMissingBad hc hroom A hd G hclique ω π U I) (by decide) ?_ ?_ ?_
  · intro b
    exact foreign_positions_one_twelfth hc hroom A hd G hclique ω π I b U.card hI hu
  · exact designated_position_count hc hroom A hd ω.1 π U
  · intro τ hτ
    have hh := (conditional_missing_contained hc hroom A hd G hclique ω π U I hne) hτ
    exact Finset.mem_biUnion.mp hh

end DoubleCritical.SpecialForms
