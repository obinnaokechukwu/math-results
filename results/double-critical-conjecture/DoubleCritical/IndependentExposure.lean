module

public import DoubleCritical.UniformExposure
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Finite independent-coordinate experiments for §6.3–6.6.
All sample spaces are finite products; success counts are literal Finset
cardinalities. No hypothesis of stochastic independence between global bad
events is used. The phase/block events apply after the manuscript's stated
conditioning, i.e. after exposed coordinates have been removed. -/
@[expose] public section
namespace DoubleCritical.FiniteExposure

open scoped BigOperators
open Finset

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- A rectangular event in the actual finite product experiment. -/
def rectangle {I : Type*} [Fintype I] {A : I→Type*}
    [∀ i, Fintype (A i)] (E : ∀ i, Finset (A i)) : Finset (∀ i, A i) :=
  Fintype.piFinset E

theorem rectangle_ratio {I : Type*} [Fintype I] {A : I→Type*}
    [∀ i, Fintype (A i)] (E : ∀ i, Finset (A i)) (d u : I→ℕ)
    (h : ∀ i, (E i).card*d i ≤ Fintype.card (A i)*u i) :
    (rectangle E).card*(∏ i,d i) ≤ Fintype.card (∀ i,A i)*(∏ i,u i) := by
  classical
  rw [rectangle,Fintype.card_piFinset,Fintype.card_pi,←Finset.prod_mul_distrib,
    ←Finset.prod_mul_distrib]
  exact Finset.prod_le_prod fun i _ => h i

/-- Only coordinates in S are tested; every other coordinate is unrestricted. -/
def selected {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
    [∀ i, Fintype (A i)] (E : ∀ i, Finset (A i)) (S : Finset I) :
    Finset (∀ i,A i) :=
  rectangle (fun i => if i∈S then E i else Finset.univ)

theorem mem_selected {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
    [∀ i, Fintype (A i)] (E : ∀ i, Finset (A i)) (S : Finset I) (w : ∀ i,A i) :
    w∈selected E S ↔ ∀ i∈S, w i∈E i := by
  classical
  simp only [selected,rectangle,Fintype.mem_piFinset]
  constructor
  · intro hw i hi
    simpa [hi] using hw i
  · intro hw i
    by_cases hi : i∈S
    · simpa [hi] using hw i hi
    · simp [hi]

theorem selected_ratio {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
    [∀ i, Fintype (A i)] (E : ∀ i, Finset (A i)) (S : Finset I) (d u : ℕ)
    (h : ∀ i∈S, (E i).card*d ≤ Fintype.card (A i)*u) :
    (selected E S).card*d^S.card ≤ Fintype.card (∀ i,A i)*u^S.card := by
  have hb (i : I) :
      (if i∈S then E i else (Finset.univ : Finset (A i))).card*
          (if i∈S then d else 1) ≤
        Fintype.card (A i)*(if i∈S then u else 1) := by
    by_cases hi : i∈S
    · simpa [hi] using h i hi
    · simp [hi]
  have ht := rectangle_ratio (fun i => if i∈S then E i else Finset.univ)
    (fun i => if i∈S then d else 1) (fun i => if i∈S then u else 1) hb
  simpa [selected,Finset.prod_ite_mem_eq,Finset.prod_const] using ht

/-- Counting the union on a common denominator; none of the events need
be disjoint, and no independence between the events is assumed. -/
theorem union_ratio {Ω I : Type*} [Fintype Ω] [DecidableEq Ω]
    (K : Finset I) (E : I→Finset Ω) (d u : ℕ)
    (h : ∀ i∈K, (E i).card*d ≤ Fintype.card Ω*u) :
    (K.biUnion E).card*d ≤ K.card * Fintype.card Ω*u := by
  calc
    _ ≤ (∑ i ∈ K,(E i).card)*d := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ i∈K,(E i).card*d := by
      classical
      have mulsum (S : Finset I) :
          (∑ i∈S,(E i).card)*d = ∑ i∈S,(E i).card*d := by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert i S hi ih =>
          rw [Finset.sum_insert hi,Finset.sum_insert hi,Nat.add_mul,ih]
      exact mulsum K
    _ ≤ ∑ _i∈K,Fintype.card Ω*u := Finset.sum_le_sum h
    _ = _ := by simp [Nat.mul_assoc]

/-- At least k independent local successes in a full product experiment.
This event is defined by its actual successful coordinates, not by an
assumed probability distribution. -/
def atLeast {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
    [∀ i,Fintype (A i)] (E : ∀ i,Finset (A i)) (k : ℕ) : Finset (∀ i,A i) :=
  Finset.univ.filter (fun w => k ≤ ((Finset.univ : Finset I).filter
    (fun i => w i∈E i)).card)

theorem atLeast_eq_union {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
    [∀ i,Fintype (A i)] (E : ∀ i,Finset (A i)) (k : ℕ) :
    atLeast E k = ((Finset.univ : Finset I).powersetCard k).biUnion (selected E) := by
  classical
  ext w
  constructor
  · intro hw
    have hc := (Finset.mem_filter.mp hw).2
    obtain ⟨S,hS,hcard⟩ := Finset.exists_subset_card_eq hc
    apply Finset.mem_biUnion.mpr
    refine ⟨S,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hcard⟩,?_⟩
    exact (mem_selected E S w).mpr fun i hi => (Finset.mem_filter.mp (hS hi)).2
  · intro hw
    obtain ⟨S,hS,hs⟩ := Finset.mem_biUnion.mp hw
    have hc := (Finset.mem_powersetCard.mp hS).2
    have hsub : S ⊆ ((Finset.univ : Finset I).filter (fun i => w i∈E i)) :=
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_selected E S w).mp hs i hi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc ▸ Finset.card_le_card hsub⟩

/-- Binomial union count and its simpler manuscript bound. For (10), take
k=32; local successes are the possible matches in unexposed blocks. -/
theorem atLeast_ratio {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
    [∀ i,Fintype (A i)] (E : ∀ i,Finset (A i)) (k d u : ℕ)
    (h : ∀ i,(E i).card*d ≤ Fintype.card (A i)*u) :
    (atLeast E k).card*d^k ≤
      (Fintype.card I)^k * Fintype.card (∀ i,A i)*u^k := by
  rw [atLeast_eq_union]
  have hU := union_ratio ((Finset.univ : Finset I).powersetCard k)
    (selected E) (d^k) (u^k) (fun S hS => by
      have hc := (Finset.mem_powersetCard.mp hS).2
      simpa [hc] using selected_ratio E S d u (fun i _ => h i))
  calc
    _ ≤ _ := hU
    _ = (Fintype.card I).choose k * Fintype.card (∀ i,A i)*u^k := by
      rw [Finset.card_powersetCard,Finset.card_univ]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _))

/-- One actually exposed ordinary vertex in one fixed, conditioned palette.
A target name not in the palette is represented by the empty target set;
a root-block ordinary domain may have size 2p instead of 3p. -/
theorem raw_one_position_bound {A : Type*} [Fintype A]
    (f : Fin 1 ↪ A) (U : Finset A) (d u : ℕ)
    (hd : d ≤ Fintype.card A) (hu : U.card ≤ u) :
    (permLanding f U).card*d ≤ Fintype.card (Equiv.Perm A)*u := by
  have hp := perm_landing_ratio f U
  simp only [pow_one] at hp
  exact (Nat.mul_le_mul_left _ hd).trans
    (hp.trans (Nat.mul_le_mul_left _ hu))

/-- Conditional bound for one unexposed block sharing a name with the
fixed earlier vertex in ANY of the other P phases. All phase bijections
are the product of the actual full finite permutations, each with its
own conditioned palette/type and empty target when a match is impossible. -/
theorem phase_match_union_bound {I : Type*} [Fintype I] [DecidableEq I]
    {A : I→Type*} [∀ i,Fintype (A i)] (f : ∀ i,Fin 1 ↪ A i)
    (U : ∀ i,Finset (A i)) (d u : ℕ)
    (hd : ∀ i,d ≤ Fintype.card (A i)) (hu : ∀ i,(U i).card≤u) :
    ((Finset.univ : Finset I).biUnion
      (fun i => selected (fun t => permLanding (f t) (U t)) {i})).card*d ≤
       Fintype.card I * Fintype.card (∀ i,Equiv.Perm (A i))*u := by
  have hb (i : I) :
      (selected (fun t => permLanding (f t) (U t)) {i}).card*d ≤
        Fintype.card (∀ i,Equiv.Perm (A i))*u := by
    simpa using selected_ratio (fun t => permLanding (f t) (U t)) {i} d u
      (fun t _ => raw_one_position_bound (f t) (U t) d u (hd t) (hu t))
  simpa using union_ratio (Finset.univ : Finset I)
    (fun i => selected (fun t => permLanding (f t) (U t)) {i}) d u
    (fun i _ => hb i)

/-- Across different blocks the still-unexposed permutations really lie
in a product of the independent block sample spaces. The conditional
recognition term in (10) follows with d=2p, u=1, k=32.
This statement does not identify which positions are exposed by an E/F
bin construction; that conditioning is a separate application obligation. -/
theorem recognition32_conditioned {B I : Type*} [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I]
    {A : B→I→Type*} [∀ b i,Fintype (A b i)]
    (f : ∀ b i,Fin 1 ↪ A b i) (U : ∀ b i,Finset (A b i)) (d : ℕ)
    (hd : ∀ b i,d≤Fintype.card (A b i)) (hu : ∀ b i,(U b i).card≤1) :
    let E (b : B) := (Finset.univ : Finset I).biUnion
      (fun i => selected (fun t => permLanding (f b t) (U b t)) {i})
    (atLeast E 32).card*d^32 ≤
      Fintype.card (∀ b i,Equiv.Perm (A b i)) *
        (Fintype.card B*Fintype.card I)^32 := by
  dsimp
  have hb b := phase_match_union_bound (f b) (U b) d 1 (hd b) (hu b)
  have he := atLeast_ratio
    (fun b => (Finset.univ : Finset I).biUnion
      (fun i => selected (fun t => permLanding (f b t) (U b t)) {i}))
    32 d (Fintype.card I) (fun b => by
      simpa [Nat.mul_comm] using hb b)
  rw [mul_pow]
  exact he.trans_eq (by ac_rfl)

end

end DoubleCritical.FiniteExposure
