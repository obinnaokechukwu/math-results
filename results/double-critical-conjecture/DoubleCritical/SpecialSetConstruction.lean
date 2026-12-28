module

public import DoubleCritical.ThreeFieldSpecialSets

/-! # Global ternary special-set construction (§5.1).
A single distinguished block carries the finite marked graph's clique
family. The other blocks are unadjusted ternary levels. The phase index
is exactly (root block, form, field value), with f=6d+3 possibilities per
root. This certificate intentionally contains no bin or probabilistic
claims. -/

@[expose] public section

namespace DoubleCritical.SpecialForms

universe u
variable {B : Type u} [Fintype B] [DecidableEq B]
variable {d : ℕ}

structure SpecialSetCertificate (b₀ : B) (M : Finset (TernaryWord d))
    (C : Finset (Finset (TernaryWord d))) (h : ℕ) where
  localSet : B → TernaryLevel d → Finset (TernaryWord d)
  localSize : ∀ b i,(localSet b i).card=3^(d-1)
  rootTraceFace : ∀ i,localSet b₀ i∩M∈C
  maximalOccurs : ∀ A,maximalFace C A → ∃ i,localSet b₀ i∩M=A
  rootSeparation : ∀ b x y,x≠y → 2≤(Finset.univ.filter (fun i : TernaryLevel d =>
    x∈localSet b i ∧ y∉localSet b i)).card
  rootSparse : ∀ b i j,i≠j → (localSet b i∩localSet b j).card<3^(d-1)-h

omit [Fintype B] [DecidableEq B] in
theorem special_sets_exist (b₀ : B) (M : Finset (TernaryWord d))
    (C : Finset (Finset (TernaryWord d))) (h : ℕ) (hh : 3≤h) (hM : M.card≤h)
    (hfaces : ∀ A∈C,A⊆M) (hempty : ∅∈C)
    (hsingle : ∀ x∈M,({x}:Finset (TernaryWord d))∈C)
    (hd : 10*h+C.card+10≤d) :
    Nonempty (SpecialSetCertificate b₀ M C h) := by
  classical
  let K := {A : C // maximalFace C A.val}
  let _ : Fintype K := Fintype.ofFinite K
  let face : K→Finset (TernaryWord d) := fun k=>k.val.val
  have hK : Fintype.card K≤C.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective (fun k : K=>k.val) Subtype.val_injective
  have hf : ∀ k,face k⊆M := fun k=>hfaces k.val.val k.val.property
  have hdK : 10*h+Fintype.card K+10≤d := by omega
  obtain ⟨F⟩ := ternary_marked_block hh M face hM hf hdK
  obtain ⟨hd₄,_,_,_,hsparse⟩ := special_parameter_conditions h C.card d hh hd
  let S : B→TernaryLevel d→Finset (TernaryWord d) := fun b i =>
    if b=b₀ then F.family.adjusted i else levelFinset i
  refine ⟨⟨S, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro b i
    by_cases hb:b=b₀
    · simpa [S,hb] using F.family.size i
    · simp [S,hb,unmarked_special_size d hd₄]
  · intro i
    simp only [S,ite_eq_left rfl,F.family.markedTrace,F.trace_exact]
    rcases reservation_trace_classification F.reservation face F.a₀ i with he | ⟨x,he⟩ | ⟨k,he⟩
    · rw [he]; exact hempty
    · rw [he]; exact hsingle x.val x.property
    · rw [he]; exact k.val.property
  · intro A hA
    let k : K := ⟨⟨A,hA.1⟩,hA⟩
    let i := (F.reservation (Sum.inr k),F.a₀)
    refine ⟨i,?_⟩
    simp only [S,ite_eq_left rfl,F.family.markedTrace,F.trace_exact]
    exact reservation_face F.reservation face F.a₀ k
  · intro b x y hxy
    by_cases hb:b=b₀
    · simpa only [S,ite_eq_left hb,MarkedAdjustment.FamilyData.separatingAdjusted] using F.ordered_pair x y hxy
    · simp only [S,ite_eq_right hb]
      exact (show 2≤4 by decide).trans (ordered_word_separation hd₄ hxy)
  · intro b i j hij
    by_cases hb:b=b₀
    · simpa only [S,ite_eq_left hb] using F.sparse_intersection i j hij
    · simp only [S,ite_eq_right hb]
      exact unmarked_special_intersection d h hd₄ hsparse hij

variable {b₀ : B} {M : Finset (TernaryWord d)} {C : Finset (Finset (TernaryWord d))}
variable {h : ℕ} (A : SpecialSetCertificate b₀ M C h)

theorem phase_count_per_root : Fintype.card (TernaryLevel d)=6*d+3 := by
  rw [level_count,ternary_card]
  omega

namespace SpecialSetCertificate

omit [Fintype B] [DecidableEq B] in
theorem certificate_trace_loss (hhered : ∀ X∈C,∀ Y,Y⊆X → Y∈C)
    (X : Finset (TernaryWord d)) (hX : X⊆M) :
    traceLoss (A.localSet b₀) X=faceLoss C X := by
  classical
  let T := fun i=>A.localSet b₀ i∩M
  exact (full_special_trace_loss M (A.localSet b₀) T (fun _=>rfl) X hX).trans
    (trace_loss_eq C T hhered A.rootTraceFace A.maximalOccurs X)

end SpecialSetCertificate

end DoubleCritical.SpecialForms
