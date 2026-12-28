module

public import DoubleCritical.NamedWitnesses
public import Mathlib.Data.Fintype.Perm

/-! # Exact finite sample space for §6.3–6.6.
The historical GroupSamples name now denotes a full s-name permutation per phase and incidence
copy, a permutation of the fixed ordinary vertex set per phase/block,
and a fair bit per block. The ordinary-vertex domain does not depend
on group permutations. Conditioning on group permutations therefore
leaves a Cartesian product of independent uniform bijections, not a
sample space filtered by success of an earlier bad-event estimate. -/

@[expose] public section

namespace DoubleCritical.SpecialForms

open IncidencePlane

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h)

abbrev GroupSamples (E : Type u) (m d : ℕ) :=
  Phases (Block E m) d→Fin m→Equiv.Perm (BinName (3^(d-1)))

abbrev LocalSamples (A : SpecialSetCertificate b₀ M C h) :=
  ∀ π : Phases (Block E m) d,∀ b : Block E m,Equiv.Perm (ordinarySet A π b)

abbrev TypeSamples (E : Type u) (m : ℕ) := Block E m→Bool

abbrev PhaseSamples (A : SpecialSetCertificate b₀ M C h) :=
  GroupSamples E m d × LocalSamples A × TypeSamples E m

omit [Field E] [Fintype E] in
theorem phase_samples_nonempty : Nonempty (PhaseSamples A) :=
  ⟨(fun _ _=>Equiv.refl _,fun _ _=>Equiv.refl _,fun _=>false)⟩

omit [Field E] in
/-- The full sample is finite by the literal canonical product of the two
independent permutation families and the block bits. Spell out the dependent
function and ordinary-subtype instances to avoid opaque synthesis at this
large nested product. No additional restriction of the sample space. -/
noncomputable instance phaseSamplesFintype
    (A : SpecialSetCertificate b₀ M C h) : Fintype (PhaseSamples A) := by
  classical
  let fg : Fintype (GroupSamples E m d) :=
    @Pi.instFintype (Phases (Block E m) d)
      (fun _ => Fin m → Equiv.Perm (BinName (3^(d-1)))) inferInstance inferInstance
      (fun _ => @Pi.instFintype (Fin m) (fun _ => Equiv.Perm (BinName (3^(d-1))))
        inferInstance inferInstance
        (fun _ => @Equiv.instFintype (BinName (3^(d-1))) (BinName (3^(d-1)))
          inferInstance inferInstance inferInstance inferInstance))
  let fl : Fintype (LocalSamples A) :=
    @Pi.instFintype (Phases (Block E m) d)
      (fun π => ∀ b : Block E m, Equiv.Perm (ordinarySet A π b))
      inferInstance inferInstance
      (fun π => @Pi.instFintype (Block E m) (fun b => Equiv.Perm (ordinarySet A π b))
        inferInstance inferInstance
        (fun b => @Equiv.instFintype (ordinarySet A π b) (ordinarySet A π b)
          inferInstance inferInstance (Finset.fintypeCoeSort _) (Finset.fintypeCoeSort _)))
  let ft : Fintype (TypeSamples E m) :=
    @Pi.instFintype (Block E m) (fun _ => Bool) inferInstance inferInstance
      (fun _ => inferInstance)
  exact @instFintypeProd (GroupSamples E m d) (LocalSamples A × TypeSamples E m)
    fg (@instFintypeProd (LocalSamples A) (TypeSamples E m) fl ft)

open scoped Classical in
omit [Field E] in
theorem phase_samples_card_pos : 0<Fintype.card (PhaseSamples A) := by
  classical
  exact Fintype.card_pos_iff.mpr (phase_samples_nonempty A)

variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable (hd : 1≤d)

/-- Fix initial (unpermuted) ordinary-to-name bijections once. Their
cardinalities follow from the same palette count with identities. -/
noncomputable def initialBijections : Bijections A (initialPalette hc hroom) :=
  chooseBijections A (initialPalette hc hroom) hd (by
    intro π b
    have he := permuted_palette_card hc hroom (fun _ _=>Equiv.refl _) π b
    simpa [permutedPalettes] using he)

/-- Restrict the actual full-name permutation to its original palette. -/
noncomputable def paletteTransport (σ : GroupSamples E m d)
    (π : Phases (Block E m) d) (b : Block E m) :
    (initialPalette hc hroom π b) ≃ (permutedPalettes hc hroom σ π b) where
  toFun x := ⟨σ π b.1 x.val,Finset.mem_map.mpr ⟨x.val,x.property,rfl⟩⟩
  invFun y := ⟨(σ π b.1).symm y.val,by
    obtain ⟨x,hx,he⟩ := Finset.mem_map.mp y.property
    rw [←he]
    simpa using hx⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)

/-- The canonical base map is transported from fixed old names, so after
fixing the independent local permutations a representative's name map
is a literal full uniform permutation applied to a fixed injection. -/
noncomputable def baseBijections (σ : GroupSamples E m d) :
    Bijections A (permutedPalettes hc hroom σ) :=
    fun π b => (initialBijections A hc hroom hd π b).trans (paletteTransport hc hroom σ π b)

noncomputable def chosenBijections (ω : PhaseSamples A) :
    Bijections A (permutedPalettes hc hroom ω.1) :=
    fun π b => (ω.2.1 π b).trans (baseBijections A hc hroom hd ω.1 π b)

/-- This is the source of independence across copy representatives. The
argument depends only on the single coordinate σ(π,copy) once the local
permutations have been exposed; all other coordinates are untouched. -/
theorem chosen_name_formula (ω : PhaseSamples A) (π : Phases (Block E m) d)
    (b : Block E m) (x : ordinarySet A π b) :
    (chosenBijections A hc hroom hd ω π b x).val =
      ω.1 π b.1 ((initialBijections A hc hroom hd π b (ω.2.1 π b x)).val) := rfl

/-- For fixed group permutations, each local permutation is in bijection
with all ordinary-to-palette bijections. This substantiates the conditional
uniformity used in the finite estimates without a new distribution axiom. -/
noncomputable def localBijectionEquiv (σ : GroupSamples E m d)
    (π : Phases (Block E m) d) (b : Block E m) :
    Equiv.Perm (ordinarySet A π b) ≃
      ((ordinarySet A π b) ≃ (permutedPalettes hc hroom σ π b)) where
  toFun f := f.trans (baseBijections A hc hroom hd σ π b)
  invFun g := g.trans (baseBijections A hc hroom hd σ π b).symm
  left_inv f := by ext x; simp
  right_inv g := by
    apply Equiv.ext
    intro x
    change baseBijections A hc hroom hd σ π b ((baseBijections A hc hroom hd σ π b).symm (g x)) = g x
    exact (baseBijections A hc hroom hd σ π b).apply_symm_apply (g x)

noncomputable def localFamilyEquiv (σ : GroupSamples E m d) :
    LocalSamples A ≃ Bijections A (permutedPalettes hc hroom σ) where
  toFun e := fun π b => localBijectionEquiv A hc hroom hd σ π b (e π b)
  invFun e := fun π b => (localBijectionEquiv A hc hroom hd σ π b).symm (e π b)
  left_inv e := by funext π b; exact (localBijectionEquiv A hc hroom hd σ π b).left_inv (e π b)
  right_inv e := by funext π b; exact (localBijectionEquiv A hc hroom hd σ π b).right_inv (e π b)

theorem chosen_bijections_uniform_fiber (σ : GroupSamples E m d)
    (e : Bijections A (permutedPalettes hc hroom σ)) :
    ∃! θ : LocalSamples A,localFamilyEquiv A hc hroom hd σ θ=e := by
  exact ⟨(localFamilyEquiv A hc hroom hd σ).symm e,
    (localFamilyEquiv A hc hroom hd σ).apply_symm_apply e,
    fun θ hθ => (localFamilyEquiv A hc hroom hd σ).injective
      (hθ.trans ((localFamilyEquiv A hc hroom hd σ).apply_symm_apply e).symm)⟩

variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

noncomputable def sampleGraph (ω : PhaseSamples A) :
    PhaseData (Vertices (Block E m) d) (Phases (Block E m) d) (BinName (3^(d-1))) (Block E m) :=
    witnessPhaseData hc hroom A ω.1 (chosenBijections A hc hroom hd ω) G hclique

noncomputable def sampleWitnesses (ω : PhaseSamples A) :
    Phases (Block E m) d→BinName (3^(d-1))→Finset (Vertices (Block E m) d) :=
    witnessList hc hroom A ω.1 (chosenBijections A hc hroom hd ω)

def sampleType (ω : PhaseSamples A) (v : Vertices (Block E m) d) : Bool := ω.2.2 v.1

theorem sample_witness_card (ω : PhaseSamples A) (π : Phases (Block E m) d) (n : BinName (3^(d-1))) :
    (sampleWitnesses A hc hroom hd ω π n).card=q :=
    witness_list_card hc hroom A ω.1 (chosenBijections A hc hroom hd ω) π n

theorem sample_witness_distinct_blocks (ω : PhaseSamples A) (π : Phases (Block E m) d) (n : BinName (3^(d-1))) :
    ((sampleWitnesses A hc hroom hd ω π n).image Prod.fst).card=q :=
    witness_list_block_card hc hroom A ω.1 (chosenBijections A hc hroom hd ω) π n

theorem sample_witness_subset (ω : PhaseSamples A) (π : Phases (Block E m) d) (n : BinName (3^(d-1))) :
    sampleWitnesses A hc hroom hd ω π n⊆(sampleGraph A hc hroom hd G hclique ω).bin π n :=
    witness_list_subset_bin hc hroom A ω.1 (chosenBijections A hc hroom hd ω) π n

theorem sample_witness_adjacent (ω : PhaseSamples A) (π : Phases (Block E m) d) (n : BinName (3^(d-1)))
    {v w : Vertices (Block E m) d}
    (hv : v∈sampleWitnesses A hc hroom hd ω π n) (hw : w∈(sampleGraph A hc hroom hd G hclique ω).special π) :
    (sampleGraph A hc hroom hd G hclique ω).graph.Adj v w :=
    witness_adjacency hc hroom A ω.1 (chosenBijections A hc hroom hd ω) G hclique π n hv hw

end DoubleCritical.SpecialForms
