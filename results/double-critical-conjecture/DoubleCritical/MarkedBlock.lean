module

public import DoubleCritical.SpecialLevelCounts

/-! # Marked-block special sets (§5.1).
Assemble the genuine reserved trace family and the pairwise fresh
adjustments, retaining exact original and trace functions in the witness.
The quantitative assumptions are the manuscript's explicit large-d
conditions; they will be discharged separately in the parameter lemma. -/

@[expose] public section

namespace DoubleCritical.SpecialForms

universe u v
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {K : Type v} [Fintype K] [DecidableEq K]
variable {d : ℕ}
variable {M : Finset (LinearLevels.Word d E)} (face : K → Finset (LinearLevels.Word d E))

structure MarkedBlockData {d : ℕ} (M : Finset (LinearLevels.Word d E)) (face : K → Finset (LinearLevels.Word d E))
    (p h : ℕ) where
  reservation : Reservations M K d
  a₀ : E
  family : MarkedAdjustment.FamilyData (P:=Level d E) M p h
  original_exact : family.original=levelFinset
  trace_exact : family.trace=reservationTrace reservation face a₀
  ordered_pair : ∀ x y, x≠y → 2≤(family.separatingAdjusted x y).card
  sparse_intersection : ∀ i j,i≠j → (family.adjusted i∩family.adjusted j).card<p-h

omit [DecidableEq K] in
theorem marked_block_exists (hE : Fintype.card E=3) (hd : 4≤d)
    (p h : ℕ) (hp : p=3^(d-1))
    (hM : M.card≤h) (hface : ∀ k,face k⊆M)
    (hreserve : 2*M.card+Fintype.card K≤2*d+1)
    (hbudget : (6*d+4)*h≤p)
    (hgap : 6+Fintype.card K+3≤2*d+1)
    (hsparse : 3^(d-2)+3*h<p-h) :
    Nonempty (MarkedBlockData (d:=d) M face p h) := by
  classical
  obtain ⟨r⟩ := reservation_exists (K:=K) (d:=d) M hreserve
  let a₀ : E := 0
  let old : Level d E → Finset (LinearLevels.Word d E) := levelFinset
  let trace := reservationTrace r face a₀
  have hold : ∀ i,(old i).card=p := fun i => by rw [show old i=levelFinset i from rfl,levelFinset_card hd,hE,← hp]
  have htrace : ∀ i,trace i⊆M := reservation_trace_subset r face a₀ hface
  have hroom : 2*p≤Fintype.card (LinearLevels.Word d E) := by
    rw [Fintype.card_fun,Fintype.card_fin,hE,show d=d-1+1 by omega,pow_succ]
    have hp' : p=3^(d-1) := hp
    omega
  have hfull : (Fintype.card (Level d E)+1)*h≤p := by
    rw [level_count,hE]
    have he : ((2*d+1)*3+1)*h=(6*d+4)*h := by ring
    rw [he]
    exact hbudget
  obtain ⟨a⟩ := MarkedAdjustment.partialFamily_exists old trace M p h hold htrace hM hroom
    Finset.univ ∅ (by simpa using hfull)
  let F : MarkedAdjustment.FamilyData (P:=Level d E) M p h := {
    original := old
    trace := trace
    adjusted := a.level
    changed := a.changed
    size := fun i => a.size i (Finset.mem_univ _)
    markedTrace := fun i => a.markedTrace i (Finset.mem_univ _)
    changedBound := fun i => a.changedBound i (Finset.mem_univ _)
    untouched := fun i x hx hc => a.untouched i (Finset.mem_univ _) x hx hc
    pairwiseFresh := fun i j hne => a.pairwiseFresh i (Finset.mem_univ _) j (Finset.mem_univ _) hne }
  refine ⟨{
    reservation := r
    a₀ := a₀
    family := F
    original_exact := rfl
    trace_exact := rfl
    ordered_pair := ?_
    sparse_intersection := ?_ }⟩
  · intro x y hxy
    by_cases hx : x∈M <;> by_cases hy : y∈M
    · let R := markLevels (E:=E) r ⟨x,hx⟩
      have hc : R.card=6 := by dsimp [R]; rw [markLevels_card,hE]
      exact F.distinct_marks_separators hx hy hxy R (by omega)
        (fun i hi=>markLevels_trace r face a₀ ⟨x,hx⟩ hi)
    · let R := (markLevels (E:=E) r ⟨x,hx⟩).filter (fun L => y∉levelFinset L)
      have hc := mark_omitting_levels r ⟨x,hx⟩ y
      rw [hE] at hc
      have hR : 4≤R.card := hc
      have hsep := F.marked_to_unmarked_separators hx hy R hR
        (fun i hi => by
          change x∈reservationTrace r face a₀ i
          rw [markLevels_trace r face a₀ ⟨x,hx⟩ (Finset.mem_filter.mp hi).1]
          simp)
        (fun i hi => (Finset.mem_filter.mp hi).2)
      omega
    · apply F.unmarked_to_marked_separators hx hy (2*d+1) (6+Fintype.card K)
      · change 2*d+1≤(Finset.univ.filter (fun i => x∈levelFinset i)).card
        rw [word_membership_count]
      · change (Finset.univ.filter (fun i => y∈reservationTrace r face a₀ i)).card≤6+Fintype.card K
        have hc := mark_trace_count r face a₀ ⟨y,hy⟩
        rw [hE] at hc
        exact hc
      · exact hgap
    · apply F.two_separators_after_adjustment hx hy
      change 4≤(Finset.univ.filter (fun L : Level d E => x∈levelFinset L ∧ y∉levelFinset L)).card
      exact ordered_word_separation hd hxy
  · intro i j hij
    have hcount := F.adjusted_intersection_card_le hM i j
    have hOld : (F.original i∩F.original j).card≤3^(d-2) := by
      change (levelFinset i∩levelFinset j).card≤3^(d-2)
      have hc := levelFinset_inter_card_le hd hij
      rw [hE] at hc
      exact hc
    omega

end DoubleCritical.SpecialForms
