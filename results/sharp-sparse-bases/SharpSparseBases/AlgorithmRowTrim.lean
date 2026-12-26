module
public import SharpSparseBases.AlgorithmTrim
import Mathlib.Tactic

/-! # Actual trim to the source threshold
The first n occupied distinct sites in explicit order are retained;
the cardinality and subset facts refer to that literal chosen set. -/
@[expose] public section
namespace SharpSparseBases.Algorithm

def trimTo {A : Type} [DecidableEq A] (order : List A) (S : Finset A) (n : ℕ) : Finset A :=
  ((order.filter fun a=>decide (a∈S)).take n).toFinset

theorem trimTo_subset {A : Type} [DecidableEq A] (order : List A) (S : Finset A) (n : ℕ) :
    trimTo order S n⊆S := by
  intro a ha
  have hm:=List.mem_toFinset.mp ha
  have hm' : a∈order.filter (fun a=>decide (a∈S)) := List.mem_of_mem_take hm
  exact of_decide_eq_true (List.mem_filter.mp hm').2

theorem trimTo_card {A : Type} [DecidableEq A] (order : List A) (S : Finset A) (n : ℕ)
    (ho : ∀ a∈S,a∈order) (hn : order.Nodup) :
    (trimTo order S n).card=min n S.card := by
  let L:=order.filter fun a=>decide (a∈S)
  have hL : L.toFinset=S := by
    ext a
    simp only [L,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h=>h.2,fun h=>⟨ho a h,h⟩⟩
  have hN : L.Nodup := hn.filter _
  have ht : (L.take n).Nodup := hN.take
  change (L.take n).toFinset.card=_
  rw [List.toFinset_card_of_nodup ht,List.length_take,←List.toFinset_card_of_nodup hN,hL]

def retainedRows {X A : Type} [DecidableEq X] (order : List X) (sites : X→Finset A) (n : ℕ) :
    List X := order.filter fun x=>decide (n≤(sites x).card)

theorem retainedRows_mem {X A : Type} [DecidableEq X] (order : List X) (sites : X→Finset A)
    (n : ℕ) (x : X) : x∈retainedRows order sites n ↔ x∈order ∧ n≤(sites x).card := by
  simp [retainedRows]

theorem trimRetained_card {A X : Type} [DecidableEq A] [DecidableEq X]
    (order : List A) (rows : List X) (sites : X→Finset A) (n : ℕ)
    (ho : ∀ x a,a∈sites x→a∈order) (hn : order.Nodup)
    (x : X) (hx : x∈retainedRows rows sites n) :
    (trimTo order (sites x) n).card=n := by
  rw [trimTo_card order (sites x) n (ho x) hn,min_eq_left]
  exact ((retainedRows_mem rows sites n x).mp hx).2

section Grid
open scoped BigOperators
variable {d : ℕ} {b : Fin d→ℕ} {Z : Fin d→Type} {X Y : Type}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [∀ i,DecidableEq (Z i)]
  {F : Finset (GridCell X Y Z)} {g : GridDraw Z b}

def trimGrid (G : RetainedGrid F g) (order : List (GridIndex b×Y)) (T0 : ℕ) :
    RetainedGrid F g where
  sites x := if T0≤(G.sites x).card then trimTo order (G.sites x) T0 else ∅
  sub_raw x := by
    split
    · exact (trimTo_subset _ _ _).trans (G.sub_raw x)
    · exact Finset.empty_subset _
  unique_column x := by
    split
    · exact (G.unique_column x).mono (trimTo_subset _ _ _)
    · simp [Set.InjOn]

omit [Fintype X] in
theorem trimGrid_subset (G : RetainedGrid F g) (order : List (GridIndex b×Y)) (T0 : ℕ)
    (x : X) : (trimGrid G order T0).sites x⊆G.sites x := by
  change (if T0≤(G.sites x).card then trimTo order (G.sites x) T0 else ∅)⊆G.sites x
  split
  · exact trimTo_subset _ _ _
  · exact Finset.empty_subset _

theorem trimGrid_exact (G : RetainedGrid F g) (order : List (GridIndex b×Y))
    (ho : ∀ p,p∈order) (hn : order.Nodup) (T0 : ℕ) :
    (∀ x∈goodRows G T0,((trimGrid G order T0).sites x).card=T0) ∧
    (∀ x∉goodRows G T0,(trimGrid G order T0).sites x=∅) := by
  constructor
  · intro x hx
    have h : T0≤(G.sites x).card := (Finset.mem_filter.mp hx).2
    change (if T0≤(G.sites x).card then trimTo order (G.sites x) T0 else ∅).card=_
    rw [ite_eq_left h,trimTo_card _ _ _ (fun p _=>ho p) hn,min_eq_left h]
  · intro x hx
    have h : ¬T0≤(G.sites x).card := fun h=>hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    change (if T0≤(G.sites x).card then trimTo order (G.sites x) T0 else ∅)=_
    rw [ite_eq_right h]

theorem goodRows_total_bound (G : RetainedGrid F g) (T T0 : ℕ)
    (hT : ∀ x,(G.sites x).card≤T) :
    totalRetainedSites G≤Fintype.card X*T0+(goodRows G T0).card*T := by
  classical
  unfold totalRetainedSites
  calc
    _ ≤ ∑ x,(T0+if x∈goodRows G T0 then T else 0) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : x∈goodRows G T0
      · have ht:=hT x
        simp [hx]
        omega
      · have hb : ¬T0≤(G.sites x).card := by simpa [goodRows] using hx
        simp [hx]
        omega
    _ = _ := by rw [Finset.sum_add_distrib,←Finset.sum_filter];simp

end Grid

end SharpSparseBases.Algorithm
