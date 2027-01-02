module
public import Erdos1189.BlockCover

@[expose] public section
namespace Erdos1189

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

def contractSupport (support : ρ → Finset ι) (N : Finset ρ) (i : ι) (mark : ρ) (r : ρ) : Finset ι :=
  if r = mark then (N.biUnion support).erase i else support r

def contractRows (R N : Finset ρ) (mark : ρ) : Finset ρ := insert mark (R \ N)

/-- The original full block and a single union row have exactly the same
coverability for every fixed outside selection, allowing reassignment. -/
theorem contract_coverable_iff (p : ι → ℕ) (support : ρ → Finset ι)
    (i : ι) (S N : Finset ρ) (mark : ρ) (hm : mark ∈ N)
    (hS : ∀ r∈S, i ∉ support r) (hN : ∀ r∈N, i ∈ support r)
    (hcard : N.card = p i) :
    RowCoverable p support (S ∪ N) ↔
      RowCoverable p (contractSupport support N i mark) (insert mark S) := by
  classical
  have hDis : Disjoint S N := Finset.disjoint_left.mpr fun r hr hn => hS r hr (hN r hn)
  have hmk : mark ∉ S := fun h => Finset.disjoint_left.mp hDis h hm
  have hEq : ∀ r∈S, contractSupport support N i mark r = support r := by
    intro r hr
    have hne : r ≠ mark := fun e => hmk (e ▸ hr)
    simp [contractSupport,hne]
  constructor
  · rintro ⟨a,ha⟩
    by_cases hOutside : RowCovers support S a
    · refine ⟨a,fun w => ?_⟩
      obtain ⟨r,hr,hh⟩ := hOutside w
      exact ⟨r,Finset.mem_insert_of_mem hr,by simpa only [RowHits,hEq r hr] using hh⟩
    · unfold RowCovers at hOutside
      push Not at hOutside
      obtain ⟨w0,hw0⟩ := hOutside
      let b : ρ → Word p := fun r => if r = mark then w0 else a r
      refine ⟨b,fun w => ?_⟩
      by_cases hHit : ∃ r∈S, RowHits support a r w
      · obtain ⟨r,hr,hh⟩ := hHit
        have hne : r ≠ mark := fun e => hmk (e ▸ hr)
        exact ⟨r,Finset.mem_insert_of_mem hr,by simpa [RowHits,hEq r hr,b,hne] using hh⟩
      · push Not at hHit
        have h0 := full_block_hits_outside p support i S N hS hN hcard a ha w0 hw0
        have h1 := full_block_hits_outside p support i S N hS hN hcard a ha w hHit
        refine ⟨mark,Finset.mem_insert_self _ _,?_⟩
        intro j hj
        have hj' : j ∈ (N.biUnion support).erase i := by simpa [contractSupport] using hj
        obtain ⟨hji,hjU⟩ := Finset.mem_erase.mp hj'
        obtain ⟨r,hr,hjr⟩ := Finset.mem_biUnion.mp hjU
        simpa [b] using (h1 r hr j hjr hji).trans (h0 r hr j hjr hji).symm
  · rintro ⟨a,ha⟩
    let e : ↥N ≃ Fin (p i) := Fintype.equivFinOfCardEq ((Fintype.card_coe N).trans hcard)
    let b : ρ → Word p := fun r => if hr : r ∈ N then Function.update (a mark) i (e ⟨r,hr⟩) else a r
    refine ⟨b,fun w => ?_⟩
    obtain ⟨r,hr,hh⟩ := ha w
    rcases Finset.mem_insert.mp hr with he | hrS
    · subst r
      let s : ↥N := e.symm (w i)
      refine ⟨s.val,Finset.mem_union_right _ s.property,?_⟩
      intro j hj
      by_cases hji : j = i
      · subst j
        simp only [b,dite_eq_left s.property,Function.update_self]
        exact (e.apply_symm_apply (w i)).symm
      · have hjU : j ∈ contractSupport support N i mark mark := by
          simpa [contractSupport] using (Finset.mem_erase.mpr ⟨hji,Finset.mem_biUnion.mpr ⟨s.val,s.property,hj⟩⟩ : j ∈ (N.biUnion support).erase i)
        simpa only [b,dite_eq_left s.property,Function.update_of_ne hji] using hh j hjU
    · have hrN : r ∉ N := fun h => Finset.disjoint_left.mp hDis hrS h
      refine ⟨r,Finset.mem_union_left _ hrS,?_⟩
      intro j hj
      simpa only [b,dite_eq_right hrN] using hh j (by rwa [hEq r hrS])

end Erdos1189
