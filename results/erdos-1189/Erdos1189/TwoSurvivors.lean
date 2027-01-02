module
public import Erdos1189.EscapeMatching

@[expose] public section
namespace Erdos1189

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

abbrev TwoCopy (p : ι→ℕ) := Σ i : ι, Fin (p i-2)

def twoCopies (p : ι→ℕ) (U : Finset ι) : Finset (TwoCopy p) := U.sigma fun _ => Finset.univ

def twoDigitCost (p : ι→ℕ) (U : Finset ι) : ℕ := ∑ i∈U, (p i-2)

omit [DecidableEq ι] in
theorem twoCopies_card (p : ι→ℕ) (U : Finset ι) : (twoCopies p U).card=twoDigitCost p U := by
  simp [twoCopies,twoDigitCost,Finset.card_sigma]

omit [DecidableEq ι] in
theorem twoCopies_mem (p : ι→ℕ) (U : Finset ι) (c : TwoCopy p) : c∈twoCopies p U ↔ c.1∈U := by
  simp [twoCopies]

omit [DecidableEq ρ] in
/-- Every matching into p-2 copies leaves two genuinely distinct symbols. -/
theorem matched_two_survivors (p : ι→ℕ) (hp : ∀ i,2≤p i) (S : Finset ρ)
    (a : ρ→Word p) (f : S→TwoCopy p) (hf : Function.Injective f) :
    ∃ b : ∀ i, Bool→Fin (p i), (∀ i, Function.Injective (b i)) ∧
      ∀ r : S, ∀ z, b (f r).1 z ≠ a r.val (f r).1 := by
  classical
  have hChoose : ∀ i, ∃ b : Bool→Fin (p i), Function.Injective b ∧
      ∀ r : S, (f r).1=i → ∀ z, b z ≠ a r.val i := by
    intro i
    let F : Finset S := Finset.univ.filter fun r => (f r).1=i
    let B : Finset (Fin (p i)) := F.image fun r => a r.val i
    have hF : F.card≤p i-2 := by
      have hs : F.image f⊆twoCopies p {i} := by
        intro c hc
        obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hc
        exact (twoCopies_mem p {i} _).mpr (Finset.mem_singleton.mpr (Finset.mem_filter.mp hr).2)
      have hc := Finset.card_le_card hs
      rw [Finset.card_image_of_injective _ hf,twoCopies_card] at hc
      simpa [twoDigitCost] using hc
    have hB : B.card≤p i-2 := (Finset.card_image_le).trans hF
    let C : Finset (Fin (p i)) := Finset.univ\B
    have hC : 1<C.card := by
      change 1 < (Finset.univ\B).card
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ B),Finset.card_univ,Fintype.card_fin]
      have := hp i
      omega
    obtain ⟨x,y,hx,hy,hxy⟩ := Finset.one_lt_card_iff.mp hC
    let b : Bool→Fin (p i) := fun z => if z then y else x
    have hb : Function.Injective b := by
      intro z z' he
      cases z <;> cases z' <;> simp_all [b]
    refine ⟨b,hb,fun r hr z he => ?_⟩
    have hbC : b z∈C := by cases z <;> simp [b,hx,hy]
    exact (Finset.mem_sdiff.mp hbC).2 (Finset.mem_image.mpr
      ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩,he.symm⟩)
  choose b hbi hb using hChoose
  exact ⟨b,hbi,fun r z=>hb _ r rfl z⟩

end Erdos1189
