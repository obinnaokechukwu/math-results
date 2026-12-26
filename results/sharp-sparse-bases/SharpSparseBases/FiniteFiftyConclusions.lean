module
public import SharpSparseBases.FiniteFiftyAssembly

/-! # Literal Latin square and group consequences of the finite-50 iteration. -/
@[expose] public section
namespace SharpSparseBases
namespace FiniteFifty
open Real
open scoped Pointwise
universe u

noncomputable def latinPairSolved {G A : Type u} [Nonempty G]
    (T : LatinTable (fun _ : Fin 2 => G) A) : SolvedTable G A EmptyMiddle G :=
  latinRestrictedTable T (Function.Embedding.refl G)
    (fun i => Fin.elim0 i) (Function.Embedding.refl A)

/-- The two selected side lists are a literal Cartesian box. -/
def pairBox {G : Type u} (R C : Finset G) : Box (fun _ : Fin 2 => G) :=
  fun i => if i=0 then R else C

theorem pairBox_cost {G : Type u} (R C : Finset G) : unitCost (pairBox R C)=R.card+C.card := by
  simp [unitCost,pairBox,Fin.sum_univ_two]

theorem latin_pair_covered {G A : Type u} [Nonempty G] [Fintype A] [DecidableEq A] [DecidableEq G]
    (T : LatinTable (fun _ : Fin 2 => G) A) (R C : Finset G) :
    pairCover (latinPairSolved T) R C⊆outputs T.map (pairBox R C) := by
  classical
  intro a ha
  obtain ⟨x,hx,hy⟩ := (mem_pairCover (latinPairSolved T) R C a).mp ha
  let z : Tuple EmptyMiddle := fun i => Fin.elim0 i
  let y := (latinPairSolved T).F x a z
  let t := Function.update (latinBaseTuple (Function.Embedding.refl G)
      (fun i : Fin 0 => (Fin.elim0 i : PUnit.{u+1} → G)) x z) (Fin.last 1) y
  refine (mem_outputs T.map (pairBox R C) a).mpr ⟨t,?_,?_⟩
  · intro i
    fin_cases i
    · simpa [t,latinBaseTuple,pairBox] using hx
    · simpa [t,pairBox,y,z] using hy
  · exact latinRestrictedTable_spec T (Function.Embedding.refl G)
      (fun i : Fin 0 => Fin.elim0 i) (Function.Embedding.refl A) x a z

/-- Actual full Latin-square finite constant, conditional only on the actual
marked moment bound needed by the low-overlap branch. -/
theorem latin_finite_fifty_of_moment {G A : Type u} [Fintype G] [Fintype A]
    [DecidableEq G] [DecidableEq A] [Nonempty G]
    (T : LatinTable (fun _ : Fin 2 => G) A) (hN : 3≤Fintype.card G)
    (S : Finset A) (hS : (S.card:ℝ)≤sqrt (Fintype.card G))
    (hm : LowOverlapMoment (latinPairSolved T) (log (Fintype.card G))) :
    ∃ B : Box (fun _ : Fin 2 => G), Covers T.map B S ∧
      (unitCost B:ℝ)≤50*sqrt (Fintype.card G)*log (log (Fintype.card G))/log (Fintype.card G) := by
  obtain ⟨R,C,hcov,hcost⟩ := pair_finite_fifty_of_moment (latinPairSolved T)
    (Fintype.card G) hN rfl rfl S hS hm
  refine ⟨pairBox R C,hcov.trans (latin_pair_covered T R C),?_⟩
  simpa [pairBox_cost] using hcost

/-- Literal group product version, no commutativity assumption, with the
single common list paid once via union of the two side lists. -/
theorem group_finite_fifty_of_moment {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (hN : 3≤Fintype.card G) (S : Finset G) (hS : (S.card:ℝ)≤sqrt (Fintype.card G))
    (hm : LowOverlapMoment (latinPairSolved (groupLatinTable G 2)) (log (Fintype.card G))) :
    ∃ B : Finset G, S⊆B^2 ∧
      (B.card:ℝ)≤50*sqrt (Fintype.card G)*log (log (Fintype.card G))/log (Fintype.card G) := by
  classical
  obtain ⟨B,hcov,hcost⟩ := latin_finite_fifty_of_moment (groupLatinTable G 2) hN S hS hm
  let C := B 0 ∪ B 1
  refine ⟨C,?_,?_⟩
  · intro a ha
    have h := hcov ha
    obtain ⟨t,ht,he⟩ := (mem_outputs groupProduct B a).mp h
    rw [←common_group_outputs_eq_pow C 2]
    refine (mem_outputs groupProduct (commonBox C) a).mpr ⟨t,?_,he⟩
    intro i
    fin_cases i
    · exact Finset.mem_union_left _ (ht 0)
    · exact Finset.mem_union_right _ (ht 1)
  · have hc : (C.card:ℝ)≤(B 0).card+(B 1).card := by exact_mod_cast Finset.card_union_le (B 0) (B 1)
    exact hc.trans (by simpa [unitCost,Fin.sum_univ_two] using hcost)

end FiniteFifty
end SharpSparseBases
