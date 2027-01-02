module
public import Erdos1189.ReciprocalMatching
public import Erdos1189.HarmonicMultiples

@[expose] public section
namespace Erdos1189

variable {ι : Type*} [DecidableEq ι]

/-- Actual rows assigned to one digit by a matching of its copies. -/
noncomputable def matchedDigitBlock (p : ι→ℕ) (U : Finset ι)
    (f : digitCopies p U→ℕ) (i : U) : Finset ℕ :=
  Finset.univ.image (fun j : Fin (p i.val-1)=>
    f ⟨⟨i.val,j⟩,(digitCopies_mem p U _).mpr i.property⟩)

omit [DecidableEq ι] in
theorem matchedDigitBlock_card (p : ι→ℕ) (U : Finset ι)
    (f : digitCopies p U→ℕ) (hf : Function.Injective f) (i : U) :
    (matchedDigitBlock p U f i).card=p i.val-1 := by
  unfold matchedDigitBlock
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have he := congrArg Subtype.val (hf hab)
    exact eq_of_heq (Sigma.mk.inj_iff.mp he).2

omit [DecidableEq ι] in
theorem matchedDigitBlock_disjoint (p : ι→ℕ) (U : Finset ι)
    (f : digitCopies p U→ℕ) (hf : Function.Injective f) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset ↥U)) (matchedDigitBlock p U f) := by
  intro i _ j _ hij
  refine Finset.disjoint_left.mpr ?_
  intro n hnI hnJ
  obtain ⟨a,_,ha⟩:=Finset.mem_image.mp hnI
  obtain ⟨b,_,hb⟩:=Finset.mem_image.mp hnJ
  have he := hf (ha.trans hb.symm)
  apply hij
  exact Subtype.ext (congrArg (fun c : ↥(digitCopies p U)=>c.val.1) he)

omit [DecidableEq ι] in
/-- The union of the actual digit blocks is exactly the image of the matching. -/
theorem matchedDigitBlock_union (p : ι→ℕ) (U : Finset ι) (f : digitCopies p U→ℕ) :
    (Finset.univ : Finset ↥U).biUnion (matchedDigitBlock p U f) = Finset.univ.image f := by
  ext n
  constructor
  · intro hn
    obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp hn
    obtain ⟨j,_,hj⟩:=Finset.mem_image.mp hi
    exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩
  · intro hn
    obtain ⟨c,_,hc⟩:=Finset.mem_image.mp hn
    let i : U := ⟨c.val.1,(digitCopies_mem p U c.val).mp c.property⟩
    refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨c.val.2,Finset.mem_univ _,?_⟩⟩
    exact (congrArg f (Subtype.ext rfl)).trans hc

omit [DecidableEq ι] in
/-- The actual matched subset has digit cost many rows. Its reciprocal sum
is bounded by the sum of harmonic multiple bounds on the genuine blocks. -/
theorem reciprocal_digit_bill (p : ι→ℕ) (U : Finset ι) (q : ι→ℕ)
    (f : digitCopies p U→ℕ) (hf : Function.Injective f)
    (hq : ∀ i∈U,0<q i) (hpos : ∀ c,0<f c)
    (hdiv : ∀ c,q c.val.1 ∣ f c) :
    (Finset.univ.image f).card=digitCost p U ∧
    reciprocalWeight (Finset.univ.image f)≤∑ i : U,(q i.val:ℚ)⁻¹*harmonic (p i.val-1) := by
  refine ⟨?_,?_⟩
  · rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_coe,digitCopies_card]
  · rw [←matchedDigitBlock_union p U f]
    unfold reciprocalWeight
    rw [Finset.sum_biUnion (matchedDigitBlock_disjoint p U f hf)]
    apply Finset.sum_le_sum
    intro i _
    change reciprocalWeight (matchedDigitBlock p U f i)≤(q i.val:ℚ)⁻¹*harmonic (p i.val-1)
    apply reciprocalWeight_multiples _ _ _ (hq i.val i.property)
    · intro n hn
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hn
      exact hpos _
    · intro n hn
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hn
      exact hdiv _
    · exact (matchedDigitBlock_card p U f hf i).le

end Erdos1189
