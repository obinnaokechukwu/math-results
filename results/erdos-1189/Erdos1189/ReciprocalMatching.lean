module
public import Erdos1189.LocalHall
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

/-- The actual reverse Hall matching: all `p_i-1` copies of each used digit
are assigned to different incident rows, even if one particular row is omitted.
This is the matching in the reciprocal equality and slack proofs. -/
theorem match_digitCopies_omit (p : ι→ℕ) (hp : ∀ i,2≤p i)
    (support : ρ→Finset ι) (R : Finset ρ) (hR : RowIrreducible p support R)
    (r : ρ) :
    ∃ f : digitCopies p (usedDigits support R) → ↥(R.erase r),
      Function.Injective f ∧ ∀ c, c.val.1∈support (f c).val := by
  classical
  let C := digitCopies p (usedDigits support R)
  have hHall : ∀ A⊆C,A.card≤((R.erase r).filter (fun s=>∃ c∈A,c.1∈support s)).card := by
    intro A hA
    by_cases he : A=∅
    · simp [he]
    let U := A.image (fun c : DigitCopy p=>c.1)
    have hU : U.Nonempty := (Finset.ne_empty_iff_nonempty.mp he).image _
    have hsub : U⊆usedDigits support R := by
      intro i hi
      obtain ⟨c,hc,rfl⟩:=Finset.mem_image.mp hi
      exact (digitCopies_mem p _ _).mp (hA hc)
    have hAU : A⊆digitCopies p U := by
      intro c hc
      exact (digitCopies_mem p _ _).mpr (Finset.mem_image.mpr ⟨c,hc,rfl⟩)
    have hcost : A.card≤digitCost p U := by
      rw [←digitCopies_card]
      exact Finset.card_le_card hAU
    have hLocal := local_hall p hp support R hR U hU hsub
    have hE : (R.erase r).filter (fun s=>∃ c∈A,c.1∈support s) = (incidentRows support R U).erase r := by
      ext s
      constructor
      · intro hs
        obtain ⟨hsr,c,hc,hcs⟩:=Finset.mem_filter.mp hs
        obtain ⟨hsne,hsR⟩:=Finset.mem_erase.mp hsr
        refine Finset.mem_erase.mpr ⟨hsne,Finset.mem_filter.mpr ⟨hsR,?_⟩⟩
        intro hd
        exact Finset.disjoint_left.mp hd hcs (Finset.mem_image.mpr ⟨c,hc,rfl⟩)
      · intro hs
        obtain ⟨hsne,hsN⟩:=Finset.mem_erase.mp hs
        obtain ⟨hsR,hnod⟩:=Finset.mem_filter.mp hsN
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hsne,hsR⟩,?_⟩
        by_contra hn
        apply hnod
        refine Finset.disjoint_left.mpr ?_
        intro i hiS hiU
        obtain ⟨c,hc,hci⟩:=Finset.mem_image.mp hiU
        exact hn ⟨c,hc,hci.symm ▸ hiS⟩
    rw [hE]
    by_cases hr : r∈incidentRows support R U
    · rw [Finset.card_erase_of_mem hr]
      omega
    · rw [Finset.erase_eq_of_notMem hr]
      omega
  exact finiteHall C (R.erase r) (fun c s=>c.1∈support s) hHall

/-- On equality in Simpson's inequality, omitting a chosen member leaves
no unused rows in the actual matching. -/
theorem match_digitCopies_equality (p : ι→ℕ) (hp : ∀ i,2≤p i)
    (support : ρ→Finset ι) (R : Finset ρ) (hR : RowIrreducible p support R)
    (r : ρ) (hr : r∈R) (he : digitCost p (usedDigits support R)=R.card-1) :
    ∃ e : ↥(digitCopies p (usedDigits support R)) ≃ ↥(R.erase r),
      ∀ c,c.val.1∈support (e c).val := by
  obtain ⟨f,hf,hrel⟩:=match_digitCopies_omit p hp support R hR r
  have hc : Fintype.card ↥(digitCopies p (usedDigits support R))=Fintype.card ↥(R.erase r) := by
    rw [Fintype.card_coe,Fintype.card_coe,digitCopies_card,Finset.card_erase_of_mem hr,he]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hc⟩)
  exact ⟨e,hrel⟩

end Erdos1189
