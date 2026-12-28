module

public import DoubleCritical.SampleAvoidanceBridge
public import DoubleCritical.WitnessExposure

/-! # §6.6 exact designated positions for fixed missing bins.
The group permutation determines each witness block and the base
bijection determines its slot before the local permutation. Two
different (bin name, repetition) pairs cannot select the same slot
in a shared block, since the base bijection is injective and the
witness-block list for one name is injective. Counting the actual
dependent positions gives exactly q times the number of missing bins. -/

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
variable (A : SpecialSetCertificate b₀ M C h)
variable (hd : 1≤d)
variable (σ : GroupSamples E m d)
variable (π : Phases (Block E m) d)
variable (U : Finset (BinName (3^(d-1))))

abbrev MissingIndex (U : Finset (BinName (3^(d-1)))) (q : ℕ) := U×Fin q

noncomputable def designatedBlock (t : MissingIndex U q) : Block E m :=
    witnessBlock hc hroom σ π t.1.val t.2

noncomputable def designatedPosition (t : MissingIndex U q) :
    Σ b : Block E m,ordinarySet A π b :=
    ⟨designatedBlock hc hroom σ π U t,
      (baseBijections A hc hroom hd σ π (designatedBlock hc hroom σ π U t)).symm
        ⟨t.1.val,witness_name_in_palette hc hroom σ π t.1.val t.2⟩⟩

/-- Distinct names in a shared witness block mean distinct actual slots. -/
theorem designated_position_injective :
    Function.Injective (designatedPosition hc hroom A hd σ π U) := by
  classical
  intro a b he
  have hb : designatedBlock hc hroom σ π U a=designatedBlock hc hroom σ π U b :=
    congrArg Sigma.fst he
  have hn : a.1=b.1 := by
    apply Subtype.ext
    let recover : (Σ b : Block E m,ordinarySet A π b)→BinName (3^(d-1)) :=
      fun s=>(baseBijections A hc hroom hd σ π s.1 s.2).val
    have hr := congrArg recover he
    simpa [recover,designatedPosition] using hr
  have hj : a.2=b.2 := by
    have he' : witnessBlock hc hroom σ π a.1.val a.2=witnessBlock hc hroom σ π a.1.val b.2 := by
      simpa only [designatedBlock,← hn] using hb
    exact witness_block_injective hc hroom σ π a.1.val he'
  exact Prod.ext hn hj

noncomputable def allDesignated : Finset (Σ b : Block E m,ordinarySet A π b) := by
  classical
  exact Finset.univ.image (designatedPosition hc hroom A hd σ π U)

noncomputable def positionsInBlock (b : Block E m) : Finset (ordinarySet A π b) := by
  classical
  exact Finset.univ.filter (fun x=>(⟨b,x⟩:Σ b : Block E m,ordinarySet A π b)∈allDesignated hc hroom A hd σ π U)

def positionTag (b : Block E m) : ordinarySet A π b ↪ (Σ b : Block E m,ordinarySet A π b) :=
    ⟨fun x => ⟨b,x⟩, by
      intro x y he
      exact Subtype.ext (congrArg (fun z : (Σ b : Block E m,ordinarySet A π b) => z.2.val) he)⟩

theorem designated_partition :
    Finset.univ.biUnion (fun b =>(positionsInBlock hc hroom A hd σ π U b).map (positionTag A π b))=
      allDesignated hc hroom A hd σ π U := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hb
    change (⟨b,x⟩ : Σ b : Block E m,ordinarySet A π b) ∈ allDesignated hc hroom A hd σ π U
    exact (Finset.mem_filter.mp hx).2
  · intro ha
    have he : (positionTag A π a.1) a.2 = a := by
      change (⟨a.1,a.2⟩ : Σ b : Block E m,ordinarySet A π b) = a
      exact Sigma.eta a
    exact Finset.mem_biUnion.mpr ⟨a.1,Finset.mem_univ _,
      Finset.mem_map.mpr ⟨a.2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,he⟩⟩

theorem designated_position_count :
    (∑ b : Block E m,(positionsInBlock hc hroom A hd σ π U b).card)=q*U.card := by
  classical
  let T (b : Block E m) := (positionsInBlock hc hroom A hd σ π U b).map (positionTag A π b)
  have hp : ((Finset.univ:Finset (Block E m)):Set (Block E m)).PairwiseDisjoint T := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro z hi hj
    obtain ⟨x,_,hx⟩ := Finset.mem_map.mp hi
    obtain ⟨y,_,hy⟩ := Finset.mem_map.mp hj
    have he := congrArg Sigma.fst (hx.trans hy.symm)
    change i = j at he
    exact hne he
  have hcard := congrArg Finset.card (designated_partition hc hroom A hd σ π U)
  rw [Finset.card_biUnion hp] at hcard
  simp only [T,Finset.card_map] at hcard
  rw [allDesignated,Finset.card_image_of_injective _ (designated_position_injective hc hroom A hd σ π U),Finset.card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at hcard
  exact hcard.trans (Nat.mul_comm _ _)

theorem designated_no_root :
    positionsInBlock hc hroom A hd σ π U π.1=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨a,_,he⟩ := Finset.mem_image.mp ((Finset.mem_filter.mp hx).2)
  exact witness_block_ne_root hc hroom σ π a.1.val a.2 (congrArg Sigma.fst he)

end DoubleCritical.SpecialForms
