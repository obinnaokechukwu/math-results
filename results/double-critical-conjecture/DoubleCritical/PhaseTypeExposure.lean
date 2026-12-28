module

public import DoubleCritical.WitnessExposure
public import DoubleCritical.SequentialExposure
public import DoubleCritical.SampleAvoidanceBridge
public import DoubleCritical.AppendixAConstants
public import Mathlib.Data.Finset.Image

/-! Actual fair independent block-type event in the concrete phase sample
space (§6.3, bound (9)). Condition on the two full permutation coordinates,
not on the success of any previous estimate. The witness-block embedding
comes from the concrete designated witnesses, not a probability axiom. -/

@[expose] public section
namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.FiniteExposure DoubleCritical.FiniteAvoidance
open scoped BigOperators

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)

local notation "P" => Phases (Block E m) d
local notation "B" => BinName (3^(d-1))
local notation "I" => P×B
local notation "T" => TypeSamples E m

/-- Actual designated witness blocks are distinct in every bin list. -/
noncomputable def typeWitnessEmbedding (σ : GroupSamples E m d) (i : I) :
    Fin q ↪ Block E m :=
  ⟨witnessBlock hc hroom σ i.1 i.2, witness_block_injective hc hroom σ i.1 i.2⟩

/-- Count typed vertices in the actual witness list by its injective
Fin q indexing. The chosen local bijections may change the vertices, but
not their blocks or the corresponding fair bits. -/
theorem sample_witness_type_count (ω : PhaseSamples A) (π : P) (n : B) (i : Bool) :
    ((sampleWitnesses A hc hroom hd ω π n).filter (fun x => sampleType A ω x=i)).card =
      ((Finset.univ : Finset (Fin q)).filter (fun j => ω.2.2 (witnessBlock hc hroom ω.1 π n j)=i)).card := by
  classical
  unfold sampleWitnesses witnessList
  rw [Finset.filter_image,Finset.card_image_of_injective _ (fun j k he =>
    witness_vertex_injective_block hc hroom A ω.1 (chosenBijections A hc hroom hd ω) π n (congrArg Prod.fst he))]
  rfl

/-- Full union of exceptional type assignments for fixed group permutations.
The local permutations do not enter this union. -/
noncomputable def typeBadFiber (σ : GroupSamples E m d) : Finset T := by
  classical
  exact (Finset.univ : Finset I).biUnion (fun i => badWitnessTypes (typeWitnessEmbedding hc hroom σ i))

theorem actual_bad_type_mem (ω : PhaseSamples A)
    (hb : badType hc hroom A hd ω) : ω.2.2 ∈ typeBadFiber hc hroom ω.1 := by
  classical
  obtain ⟨π,n,i,hi⟩ := hb
  rw [sample_witness_type_count hc hroom A hd ω π n i] at hi
  unfold typeBadFiber
  refine Finset.mem_biUnion.mpr ⟨(π,n),Finset.mem_univ _,?_⟩
  simp only [badWitnessTypes,Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨!i,?_⟩
  change ((Finset.univ : Finset (Fin q)).filter
    (fun j => ω.2.2 (witnessBlock hc hroom ω.1 π n j) ≠ !i)).card≤1
  have hs : (Finset.univ : Finset (Fin q)).filter
        (fun j => ω.2.2 (witnessBlock hc hroom ω.1 π n j) ≠ !i) =
      Finset.univ.filter (fun j => ω.2.2 (witnessBlock hc hroom ω.1 π n j)=i) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    cases i <;> cases (ω.2.2 (witnessBlock hc hroom ω.1 π n j)) <;> decide
  rw [hs]
  exact hi

/-- Uniform bound on every full type-bit fibre, independently of both
permutation families. -/
theorem actual_type_fiber_count (σ : GroupSamples E m d) :
    (typeBadFiber hc hroom σ).card * 2^q ≤
      Fintype.card T * (Fintype.card I * (2*(q+1))) := by
  classical
  have h := witness_type_union (typeWitnessEmbedding hc hroom σ)
  simpa [typeBadFiber,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

/-- The literal bad event 0 in the full, unconditioned finite experiment
satisfies the cross-multiplied form of (9). -/
theorem actual_bad_type_count :
    (badSets hc hroom A hd G hclique 0).card * 2^q ≤
      Fintype.card (PhaseSamples A) * (Fintype.card I * (2*(q+1))) := by
  classical
  let historyEmbed : (GroupSamples E m d × LocalSamples A) → PhaseSamples A :=
    fun z => (z.1,z.2,fun _ => false)
  have historyEmbed_injective : Function.Injective historyEmbed := by
    intro z w he
    exact Prod.ext (congrArg (fun v : PhaseSamples A => v.1) he)
      (congrArg (fun v : PhaseSamples A => v.2.1) he)
  let historyF : Fintype (GroupSamples E m d × LocalSamples A) :=
    @Fintype.ofInjective _ _ (phaseSamplesFintype A) historyEmbed historyEmbed_injective
  let histories : Finset (GroupSamples E m d × LocalSamples A) := Finset.univ
  let next : (GroupSamples E m d × LocalSamples A) → Finset T :=
    fun z => typeBadFiber hc hroom z.1
  let X := extendHistories histories next
  let reassemble : ((GroupSamples E m d × LocalSamples A) × T) → PhaseSamples A :=
    fun z => (z.1.1,z.1.2,z.2)
  have hsub : badSets hc hroom A hd G hclique 0 ⊆ X.image reassemble := by
    intro ω hω
    have hb : badType hc hroom A hd ω := by
      change ω ∈ Finset.univ.filter (badEvent hc hroom A hd G hclique 0) at hω
      simpa [badEvent] using (Finset.mem_filter.mp hω).2
    refine Finset.mem_image.mpr ⟨((ω.1,ω.2.1),ω.2.2),?_,?_⟩
    · change ((ω.1,ω.2.1),ω.2.2) ∈ histories.biUnion
          (fun z => (next z).image (fun a => (z,a)))
      apply Finset.mem_biUnion.mpr
      refine ⟨(ω.1,ω.2.1),?_,?_⟩
      · simp only [histories,Finset.mem_univ]
      · exact Finset.mem_image.mpr ⟨ω.2.2,actual_bad_type_mem hc hroom A hd ω hb,rfl⟩
    · rfl
  have hcount := extend_history_count histories next (2^q)
    (Fintype.card I*(2*(q+1))) (fun a _ => actual_type_fiber_count hc hroom a.1)
  calc
    _ ≤ (X.image reassemble).card * 2^q := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ X.card * 2^q := Nat.mul_le_mul_right _ Finset.card_image_le
    _ ≤ histories.card * Fintype.card T * (Fintype.card I*(2*(q+1))) := hcount
    _ = _ := by
      have hhist : histories.card = @Fintype.card (GroupSamples E m d × LocalSamples A) historyF :=
        Finset.card_univ
      let typeF : Fintype T := inferInstance
      let productF : Fintype ((GroupSamples E m d × LocalSamples A) × T) :=
        @instFintypeProd _ _ historyF typeF
      have hprod : histories.card * Fintype.card T = Fintype.card (PhaseSamples A) := by
        rw [hhist]
        calc
          _ = @Fintype.card ((GroupSamples E m d × LocalSamples A) × T) productF :=
            (card_prod_explicit_instances historyF typeF productF).symm
          _ = _ := @Fintype.card_congr _ _ productF _
            (Equiv.prodAssoc (GroupSamples E m d) (LocalSamples A) T)
      exact congrArg (fun n : ℕ => n * (Fintype.card I * (2*(q+1)))) hprod

/-- Separate numerical budget: once (9)'s explicit arithmetic is below
1/16, the concrete first bad set satisfies the selection theorem's bound. -/
theorem actual_bad_type_small
    (hnum : 16*(Fintype.card I*(2*(q+1)))≤2^q) :
    16*(badSets hc hroom A hd G hclique 0).card≤Fintype.card (PhaseSamples A) := by
  apply Nat.le_of_mul_le_mul_right (c := 2^q) _ (Nat.pow_pos_iff.mpr (Or.inl (by decide)))
  calc
    _ = 16*((badSets hc hroom A hd G hclique 0).card*2^q) := by rw [Nat.mul_assoc]
    _ ≤ 16*(Fintype.card (PhaseSamples A)*(Fintype.card I*(2*(q+1)))) :=
      Nat.mul_le_mul_left _ (actual_bad_type_count hc hroom A hd G hclique)
    _ = Fintype.card (PhaseSamples A)*(16*(Fintype.card I*(2*(q+1)))) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hnum

omit [Field E] [DecidableEq E] in
/-- The exact manuscript count of phase/name lists. -/
theorem type_list_count :
    Fintype.card I = (Fintype.card (Block E m)*(6*d+3))*(9*3^(d-1)) := by
  rw [Fintype.card_prod,SpecialSetCertificate.global_phase_count]
  simp [BinName,Fintype.card_prod]

/-- Appendix A arithmetic at the actual special-form sample cardinalities.
The block count and witness count are the stated numerical parameters,
not assumed event/probability estimates. -/
theorem actual_bad_type_small96
    (hd96 : d=96) (hq96 : q=ExplicitConstants.q96)
    (hm96 : Fintype.card (Block E m)=ExplicitConstants.m96) :
    16*(badSets hc hroom A hd G hclique 0).card≤Fintype.card (PhaseSamples A) := by
  apply actual_bad_type_small hc hroom A hd G hclique
  rw [type_list_count (E:=E) (m:=m) (d:=d),hm96,hd96,hq96]
  have h9 := le_of_lt ExplicitConstants.appendixA_bound9_num
  simpa [ExplicitConstants.P96,ExplicitConstants.f96,ExplicitConstants.s96,
    ExplicitConstants.p96,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.add_comm] using h9

end DoubleCritical.SpecialForms
