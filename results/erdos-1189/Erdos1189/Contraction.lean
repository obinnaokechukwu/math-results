module
public import Erdos1189.ContractCoverable

@[expose] public section
namespace Erdos1189

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

omit [DecidableEq ι] [DecidableEq ρ] in
private theorem coverable_support_agrees (p : ι → ℕ) (A B : ρ → Finset ι) (S : Finset ρ)
    (h : ∀ r∈S, A r = B r) : RowCoverable p A S ↔ RowCoverable p B S := by
  constructor <;> rintro ⟨a,ha⟩ <;> refine ⟨a,fun w => ?_⟩ <;>
    obtain ⟨r,hr,hh⟩ := ha w
  · exact ⟨r,hr,by simpa only [RowHits, h r hr] using hh⟩
  · exact ⟨r,hr,by simpa only [RowHits, ← h r hr] using hh⟩

/-- The labelled contraction at a digit of degree equal to its alphabet size. -/
theorem contract_irreducible_iff (p : ι → ℕ) (support : ρ → Finset ι)
    (R : Finset ρ) (i : ι) (mark : ρ)
    (hm : mark ∈ incidentRows support R {i})
    (hcard : (incidentRows support R {i}).card = p i) :
    RowIrreducible p support R ↔
      RowIrreducible p (contractSupport support (incidentRows support R {i}) i mark)
        (contractRows R (incidentRows support R {i}) mark) := by
  classical
  let N := incidentRows support R {i}
  let S := R \ N
  let C := contractSupport support N i mark
  have hNR : N ⊆ R := Finset.filter_subset _ _
  have hN : ∀ r∈N, i ∈ support r := by
    intro r hr
    have hd := (Finset.mem_filter.mp hr).2
    by_contra hn
    exact hd (Finset.disjoint_left.mpr fun j hj hs => hn (Finset.mem_singleton.mp hs ▸ hj))
  have hS : ∀ r∈S, i ∉ support r := by
    intro r hr hi
    have hd : ¬ Disjoint (support r) ({i}:Finset ι) := fun h => Finset.disjoint_left.mp h hi (Finset.mem_singleton_self i)
    exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hr).1,hd⟩)
  have hmS : mark ∉ S := fun h => (Finset.mem_sdiff.mp h).2 hm
  have hSR : S ⊆ R := Finset.sdiff_subset
  have hUnion : S ∪ N = R := Finset.sdiff_union_of_subset hNR
  have hEq : ∀ r∈S, C r = support r := by
    intro r hr
    have hne : r ≠ mark := fun h => hmS (h ▸ hr)
    simp [C,contractSupport,hne]
  have hOut : RowCoverable p C S ↔ RowCoverable p support S := coverable_support_agrees p C support S hEq
  have hFull := contract_coverable_iff p support i S N mark hm hS hN hcard
  rw [hUnion] at hFull
  have hDelOut (r : ρ) (hr : r ∈ S) :
      RowCoverable p support (R.erase r) ↔ RowCoverable p C ((insert mark S).erase r) := by
    have hrN : r ∉ N := (Finset.mem_sdiff.mp hr).2
    have hrm : r ≠ mark := fun h => hmS (h ▸ hr)
    have hU : S.erase r ∪ N = R.erase r := by
      ext x
      rw [← hUnion]
      simp only [Finset.mem_union,Finset.mem_erase]
      constructor
      · rintro (⟨hxr,hxS⟩ | hxN)
        · exact ⟨hxr,Or.inl hxS⟩
        · exact ⟨fun e => hrN (e ▸ hxN),Or.inr hxN⟩
      · rintro ⟨hxr,hxS | hxN⟩
        · exact Or.inl ⟨hxr,hxS⟩
        · exact Or.inr hxN
    have hE : insert mark (S.erase r) = (insert mark S).erase r := by
      ext x
      simp only [Finset.mem_insert,Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨hxr,hxS⟩)
        · exact ⟨Ne.symm hrm,Or.inl rfl⟩
        · exact ⟨hxr,Or.inr hxS⟩
      · rintro ⟨hxr,hxm | hxS⟩
        · exact Or.inl hxm
        · exact Or.inr ⟨hxr,hxS⟩
    rw [← hU,← hE]
    exact contract_coverable_iff p support i (S.erase r) N mark hm
      (fun x hx => hS x (Finset.mem_erase.mp hx).2) hN hcard
  have hDelIn (r : ρ) (hr : r ∈ N) :
      RowCoverable p support (R.erase r) → RowCoverable p support S := by
    intro h
    have hU : S ∪ N.erase r = R.erase r := by
      ext x
      rw [← hUnion]
      simp only [Finset.mem_union,Finset.mem_erase]
      constructor
      · rintro (hxS | ⟨hxr,hxN⟩)
        · exact ⟨fun e => (Finset.mem_sdiff.mp hxS).2 (e.symm ▸ hr),Or.inl hxS⟩
        · exact ⟨hxr,Or.inr hxN⟩
      · rintro ⟨hxr,hxS | hxN⟩
        · exact Or.inl hxS
        · exact Or.inr ⟨hxr,hxN⟩
    rw [← hU] at h
    apply incomplete_block_cover p support i S (N.erase r) hS (fun x hx => hN x (Finset.mem_erase.mp hx).2) _ h
    rw [Finset.card_erase_of_mem hr]
    have hcardN : N.card = p i := hcard
    have hpos : 0 < N.card := Finset.card_pos.mpr ⟨r,hr⟩
    omega
  have hMarkErase : (insert mark S).erase mark = S := Finset.erase_insert hmS
  change RowIrreducible p support R ↔ RowIrreducible p C (insert mark S)
  rw [rowIrreducible_iff_erase,rowIrreducible_iff_erase]
  constructor
  · rintro ⟨hR,hRdel⟩
    refine ⟨hFull.mp hR,?_⟩
    intro r hr hc
    rcases Finset.mem_insert.mp hr with he | hrS
    · subst r
      rw [hMarkErase] at hc
      have hsubset : S ⊆ R.erase mark := fun x hx => Finset.mem_erase.mpr
        ⟨fun e => hmS (e ▸ hx),hSR hx⟩
      exact hRdel mark (hNR hm) (rowCoverable_mono hsubset (hOut.mp hc))
    · exact hRdel r (hSR hrS) ((hDelOut r hrS).mpr hc)
  · rintro ⟨hC,hCdel⟩
    refine ⟨hFull.mpr hC,?_⟩
    intro r hr hc
    by_cases hrN : r ∈ N
    · have hd : RowCoverable p C S := hOut.mpr (hDelIn r hrN hc)
      exact hCdel mark (Finset.mem_insert_self _ _) (hMarkErase.symm ▸ hd)
    · have hrS : r ∈ S := Finset.mem_sdiff.mpr ⟨hr,hrN⟩
      exact hCdel r (Finset.mem_insert_of_mem hrS) ((hDelOut r hrS).mp hc)

end Erdos1189
