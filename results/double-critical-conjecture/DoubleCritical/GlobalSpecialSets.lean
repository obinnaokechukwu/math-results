module

public import DoubleCritical.SpecialParameters

/-! # Disjoint blocks of special sets (§5.1).
The block tag is visible in every vertex and phase. Each phase uses
its local marked/unmarked family, so a pair in different blocks is
separated by any of the local phases containing the first vertex. -/

@[expose] public section

namespace DoubleCritical.SpecialForms

universe u v w
variable {B : Type u} [Fintype B] [DecidableEq B]
variable {W : Type v} [Fintype W] [DecidableEq W] [Nontrivial W]
variable {L : Type w} [Fintype L] [DecidableEq L]
variable (S : B → L → Finset W)

def tag (b : B) : W ↪ B×W := ⟨fun x=>(b,x),fun _x _y he=>congrArg Prod.snd he⟩
def globalSpecial (π : B×L) : Finset (B×W) := (S π.1 π.2).map (tag π.1)

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] [Nontrivial W] [Fintype L] [DecidableEq L] in
theorem global_membership (π : B×L) (x : B×W) :
    x∈globalSpecial S π ↔ x.1=π.1 ∧ x.2∈S π.1 π.2 := by
  rcases π with ⟨b,l⟩
  rcases x with ⟨c,y⟩
  simp only [globalSpecial,Finset.mem_map]
  constructor
  · rintro ⟨z,hz,he⟩
    have hbc := congrArg Prod.fst he
    have hzy : z=y := congrArg Prod.snd he
    refine ⟨hbc.symm,?_⟩
    rw [← hzy]
    exact hz
  · rintro ⟨rfl,hy⟩
    exact ⟨y,hy,rfl⟩

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] [Nontrivial W] [Fintype L] [DecidableEq L] in
theorem global_special_size (p : ℕ) (hsize : ∀ b l,(S b l).card=p) (π : B×L) :
    (globalSpecial S π).card=p := by rw [globalSpecial,Finset.card_map,hsize]

omit [Fintype W] [DecidableEq L] in
theorem global_ordered_pair (hsep : ∀ b x y,x≠y →
    2≤(Finset.univ.filter (fun l : L => x∈S b l ∧ y∉S b l)).card)
    {x y : B×W} (hne : x≠y) :
    2≤(Finset.univ.filter (fun π : B×L => x∈globalSpecial S π ∧ y∉globalSpecial S π)).card := by
  classical
  let e : L ↪ B×L := tag x.1
  by_cases hb : x.1=y.1
  · have hw : x.2≠y.2 := fun he => hne (Prod.ext hb he)
    let U := Finset.univ.filter (fun l : L => x.2∈S x.1 l ∧ y.2∉S x.1 l)
    have hsub : U.map e⊆Finset.univ.filter (fun π : B×L => x∈globalSpecial S π ∧ y∉globalSpecial S π) := by
      intro π hπ
      obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hπ
      have hu := (Finset.mem_filter.mp hl).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(global_membership _ _ _).mpr ⟨rfl,hu.1⟩,
        fun he => hu.2 ((global_membership _ _ _).mp he).2⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_map] at hc
    exact (hsep x.1 x.2 y.2 hw).trans hc
  · obtain ⟨z,hz⟩ := exists_ne x.2
    let U := Finset.univ.filter (fun l : L => x.2∈S x.1 l ∧ z∉S x.1 l)
    have hsub : U.map e⊆Finset.univ.filter (fun π : B×L => x∈globalSpecial S π ∧ y∉globalSpecial S π) := by
      intro π hπ
      obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hπ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(global_membership _ _ _).mpr ⟨rfl,(Finset.mem_filter.mp hl).2.1⟩,
        fun he => hb ((global_membership _ _ _).mp he).1.symm⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_map] at hc
    exact (hsep x.1 x.2 z hz.symm).trans hc

omit [Fintype B] [Fintype W] [Nontrivial W] [Fintype L] [DecidableEq L] in
theorem global_sparse_intersection (p h : ℕ) (hpos : h<p)
    (hsparse : ∀ b i j,i≠j → (S b i∩S b j).card<p-h)
    {π ρ : B×L} (hne : π≠ρ) :
    (globalSpecial S π∩globalSpecial S ρ).card<p-h := by
  classical
  rcases π with ⟨b,i⟩
  rcases ρ with ⟨c,j⟩
  by_cases hb : b=c
  · subst c
    have hij : i≠j := fun he => hne (Prod.ext rfl he)
    rw [globalSpecial,globalSpecial,← Finset.map_inter,Finset.card_map]
    exact hsparse b i j hij
  · have hem : globalSpecial S (b,i)∩globalSpecial S (c,j)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hb (((global_membership _ _ _).mp (Finset.mem_inter.mp hx).1).1.symm.trans
        ((global_membership _ _ _).mp (Finset.mem_inter.mp hx).2).1)
    simp [hem,Nat.sub_pos_of_lt hpos]

end DoubleCritical.SpecialForms
