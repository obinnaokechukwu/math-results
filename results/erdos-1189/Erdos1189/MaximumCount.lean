module
public import Erdos1189.MaximumModulus
public import Mathlib.Data.Finset.Powerset
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

theorem equalityModuli_mixed_mem (p a : ℕ) (hp : p.Prime) (hp3 : 3≤p)
    (B : Finset ℕ) (j : ℕ) (hj : j<a) :
    heightModulus p true j∈equalityModuli p a B ↔ j∈B := by
  constructor
  · intro h
    obtain ⟨r,hr,he⟩:=Finset.mem_image.mp h
    cases r with
    | none =>
      have hEq := heightModulus_injective p hp hp3 he
      omega
    | some r =>
      rcases r with ⟨b,k⟩
      obtain ⟨hb,hk⟩ := heightModulus_injective p hp hp3 he
      subst b; subst k
      exact (mixed_mem_markedRows _ _ j).mp hr
  · intro h
    exact Finset.mem_image.mpr ⟨some (true,j),(mixed_mem_markedRows _ _ j).mpr h,rfl⟩

theorem equalityModuli_injOn (p a : ℕ) (hp : p.Prime) (hp3 : 3≤p) :
    Set.InjOn (equalityModuli p a) {B | B⊆Finset.range a} := by
  intro B hB C hC he
  ext j
  by_cases h : j<a
  · rw [←equalityModuli_mixed_mem p a hp hp3 B j h,
      ←equalityModuli_mixed_mem p a hp hp3 C j h,he]
  · exact ⟨fun hj => False.elim (h (Finset.mem_range.mp (hB hj))),
      fun hj => False.elim (h (Finset.mem_range.mp (hC hj)))⟩

/-- The manuscript's bijection is literal: a maximum-height mixed row
is present, and the lower mixed-height set is recovered uniquely. -/
theorem classification_unique (p a : ℕ) (hp : p.Prime) (hp3 : 3≤p)
    (S : Finset ℕ) (hS : ValidModuli S) (hd :∀ n∈S,n∣heightModulus p true a)
    (htop : heightModulus p true a∈S) (hcard : S.card=a+p) :
    Irreducible S ↔ ∃! B : Finset ℕ,
      B⊆Finset.range a ∧ p-1≤B.card ∧ S=equalityModuli p a B := by
  rw [classification p a hp hp3 S hS hd htop hcard]
  constructor
  · rintro ⟨B,hB,hc,he⟩
    refine ⟨B,⟨hB,hc,he⟩,?_⟩
    rintro C ⟨hC,_,hEq⟩
    exact equalityModuli_injOn p a hp hp3 hC hB (hEq.symm.trans he)
  · rintro ⟨B,hB,_⟩
    exact ⟨B,hB⟩

def equalityHeights (a : ℕ) : Finset (Finset ℕ) :=
  (Finset.range a).powerset.filter fun B=>2≤B.card

theorem mem_equalityHeights (a : ℕ) (B : Finset ℕ) :
    B∈equalityHeights a ↔ B⊆Finset.range a ∧ 2≤B.card := by
  simp [equalityHeights]

theorem equalityHeights_card (a : ℕ) : (equalityHeights a).card=2^a-a-1 := by
  classical
  let V := Finset.range a
  let Z := V.powersetCard 0 ∪ V.powersetCard 1
  have hZ : Z⊆V.powerset := by
    intro B hB
    rcases Finset.mem_union.mp hB with h | h
    · exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp h).1
    · exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp h).1
  have hDis : Disjoint (V.powersetCard 0) (V.powersetCard 1) := by
    apply Finset.disjoint_left.mpr
    intro B h0 h1
    have h0' := (Finset.mem_powersetCard.mp h0).2
    have h1' := (Finset.mem_powersetCard.mp h1).2
    omega
  have hE : equalityHeights a=V.powerset \ Z := by
    ext B
    rw [mem_equalityHeights,Finset.mem_sdiff,Finset.mem_powerset]
    simp only [Z,Finset.mem_union,Finset.mem_powersetCard]
    change B⊆V ∧ 2≤B.card ↔ B⊆V ∧ ¬((B⊆V ∧ B.card=0)∨(B⊆V ∧ B.card=1))
    constructor
    · rintro ⟨h,c⟩
      exact ⟨h,by rintro (⟨_,h0⟩ | ⟨_,h1⟩) <;> omega⟩
    · rintro ⟨h,c⟩
      exact ⟨h,by by_contra hn; have hd : B.card=0∨B.card=1 := by omega
                  exact c (hd.elim (fun h0=>Or.inl ⟨h,h0⟩) (fun h1=>Or.inr ⟨h,h1⟩))⟩
  rw [hE,Finset.card_sdiff_of_subset hZ,Finset.card_powerset]
  change 2^V.card-Z.card=2^a-a-1
  change 2^V.card-(V.powersetCard 0 ∪ V.powersetCard 1).card=2^a-a-1
  rw [Finset.card_union_of_disjoint hDis,Finset.card_powersetCard,Finset.card_powersetCard]
  simp [V,Nat.choose_one_right,Nat.sub_sub,Nat.add_comm]

def maximumSets (k : ℕ) : Finset (Finset ℕ) :=
  (equalityHeights (k-3)).image (equalityModuli 3 (k-3))

theorem maximumSets_spec (k : ℕ) (hk : 5≤k) (S : Finset ℕ) :
    S∈maximumSets k ↔ Irreducible S ∧ S.card=k ∧ 3*2^(k-3)∈S := by
  rw [maximumSets,Finset.mem_image,maximum_family k hk S]
  simp only [mem_equalityHeights]
  exact ⟨fun ⟨B,h,he⟩=>⟨B,h.1,h.2,he.symm⟩,
    fun ⟨B,hB,hc,he⟩=>⟨B,⟨hB,hc⟩,he.symm⟩⟩

theorem maximumSets_card (k : ℕ) (hk : 5≤k) :
    (maximumSets k).card=2^(k-3)-(k-2) := by
  rw [maximumSets,Finset.card_image_of_injOn
    (fun B hB C hC he=>equalityModuli_injOn 3 (k-3) (by decide) (by decide)
      (show B⊆Finset.range (k-3) from (mem_equalityHeights _ _).mp hB |>.1)
      (show C⊆Finset.range (k-3) from (mem_equalityHeights _ _).mp hC |>.1) he),
    equalityHeights_card]
  omega

end Erdos1189
