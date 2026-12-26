module
public import SharpSparseBases.Tables
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-! Actual integer (non-modular) representation on prime-restricted axes.
The natural-number shift is chosen by subtraction, with every bound made
explicit. -/
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases

/-- A basis in the sense of the manuscript: exactly h summands, allowing repetition. -/
def NatBasisCovers (h : ℕ) (A B : Set ℕ) : Prop :=
  ∀ a∈A, ∃ t : Fin h → ℕ, (∀ i,t i∈B) ∧ ∑ i,t i=a

def IntBasisCovers (h : ℕ) (A B : Set ℤ) : Prop :=
  ∀ a∈A, ∃ t : Fin h → ℤ, (∀ i,t i∈B) ∧ ∑ i,t i=a

def PrimeShiftCovers (d : ℕ) (A P D : Set ℕ) : Prop :=
  ∀ a∈A, ∃ t : Fin d → ℕ, (∀ i,t i∈P) ∧ ∃ y∈D, (∑ i,t i)+y=a

theorem primeShiftCovers_union {d : ℕ} {A P D : Set ℕ}
    (h : PrimeShiftCovers d A P D) : NatBasisCovers (d+1) A (P∪D) := by
  intro a ha
  obtain ⟨t,ht,y,hy,hs⟩ := h a ha
  refine ⟨Fin.snoc t y,?_,?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [hy]
    · simp [ht]
  · simpa [Fin.sum_univ_castSucc] using hs

/-- Number of entries of a union is at most the stated separate charges. -/
theorem primeUnion_card_le (P D : Finset ℕ) :
    (P∪D).card ≤ P.card+D.card := Finset.card_union_le _ _

/-- d=e+1 prime axes: the first is the row, e are intermediate. -/
def primeTotal {P : Finset ℕ} {e : ℕ} (x : {p // p ∈ P})
    (z : Fin e → {p // p ∈ P}) : ℕ :=
  x.val + ∑ i,(z i).val

theorem primeTotal_le {P : Finset ℕ} {e M : ℕ}
    (hP : ∀ p∈P, p≤M) (x : {p // p ∈ P}) (z : Fin e → {p // p ∈ P}) :
    primeTotal x z ≤ (e+1)*M := by
  have hz : (∑ i,(z i).val)≤e*M := by
    calc
      _ ≤ ∑ _i : Fin e,M := Finset.sum_le_sum (fun i _ ↦ hP _ (z i).property)
      _ = _ := by simp
  have hx := hP _ x.property
  unfold primeTotal
  rw [Nat.add_mul]
  omega

theorem primeTotal_pos {P : Finset ℕ} {e : ℕ}
    (hP : ∀ p∈P,p.Prime) (x : {p // p ∈ P}) (z : Fin e → {p // p ∈ P}) :
    0<primeTotal x z := by
  have h := (hP _ x.property).pos
  unfold primeTotal
  omega

theorem primeTotal_update {P : Finset ℕ} {e : ℕ} (x : {p // p ∈ P})
    (z : Fin e → {p // p ∈ P}) (i : Fin e) (q q' : {p // p ∈ P})
    (h : primeTotal x (Function.update z i q) =
      primeTotal x (Function.update z i q')) : q=q' := by
  apply Subtype.ext
  unfold primeTotal at h
  have heq : ∑ j∈Finset.univ.erase i, (Function.update z i q j).val =
      ∑ j∈Finset.univ.erase i, (Function.update z i q' j).val := by
    apply Finset.sum_congr rfl
    intro j hj
    have hne := Finset.ne_of_mem_erase hj
    simp [Function.update_of_ne hne]
  have h1 := Finset.sum_erase_add (f:=fun j ↦ (Function.update z i q j).val)
    Finset.univ (Finset.mem_univ i)
  have h2 := Finset.sum_erase_add (f:=fun j ↦ (Function.update z i q' j).val)
    Finset.univ (Finset.mem_univ i)
  simp at h1 h2
  omega

/-- A genuine solved Latin table on restricted prime alphabets, with
integer target and output (not residues). -/
def primeSolvedTable {P A : Finset ℕ} {e M N : ℕ}
    (hprime : ∀ p∈P,p.Prime) (hP : ∀ p∈P,p≤M)
    (hA : ∀ a∈A,(e+1)*M≤a ∧ a≤N) :
    SolvedTable {p // p∈P} {a // a∈A} (fun _ : Fin e ↦ {p // p∈P}) (Fin N) where
  F x a z := ⟨a.val-primeTotal x z, by
    have hp := primeTotal_pos hprime x z
    have ha := (hA _ a.property).2
    have hh := (primeTotal_le hP x z).trans (hA _ a.property).1
    omega⟩
  injective_row a z := by
    intro x y h
    apply Subtype.ext
    have h' := congrArg Fin.val h
    change a.val-primeTotal x z=a.val-primeTotal y z at h'
    have hx := (primeTotal_le hP x z).trans (hA _ a.property).1
    have hy := (primeTotal_le hP y z).trans (hA _ a.property).1
    unfold primeTotal at *
    omega
  injective_target x z := by
    intro a a' h
    apply Subtype.ext
    have h' := congrArg Fin.val h
    change a.val-primeTotal x z=a'.val-primeTotal x z at h'
    have hx := primeTotal_le hP x z
    have ha := (hA _ a.property).1
    have ha' := (hA _ a'.property).1
    omega
  injective_middle x a z i := by
    intro q q' h
    apply primeTotal_update x z i q q'
    have h' := congrArg Fin.val h
    change a.val-primeTotal x (Function.update z i q)=
      a.val-primeTotal x (Function.update z i q') at h'
    have hq := (primeTotal_le hP x (Function.update z i q)).trans (hA _ a.property).1
    have hq' := (primeTotal_le hP x (Function.update z i q')).trans (hA _ a.property).1
    omega

/-- Each represented target is exactly the sum of the prime coordinates and
the natural shift, no modular lifting. -/
theorem primeSolvedTable_sum {P A : Finset ℕ} {e M N : ℕ}
    (hprime : ∀ p∈P,p.Prime) (hP : ∀ p∈P,p≤M)
    (hA : ∀ a∈A,(e+1)*M≤a ∧ a≤N)
    (x : {p // p∈P}) (a : {a // a∈A}) (z : Fin e → {p // p∈P}) :
    primeTotal x z + ((primeSolvedTable hprime hP hA).F x a z).val = a.val := by
  change primeTotal x z + (a.val-primeTotal x z)=a.val
  have h := (primeTotal_le hP x z).trans (hA _ a.property).1
  omega

/-- Union the actual prime sides and lift last columns to natural shifts. -/
def primeSideUnion {P : Finset ℕ} {e : ℕ} (X : Finset {p // p∈P})
    (Z : Fin e → Finset {p // p∈P}) : Finset ℕ :=
  X.image Subtype.val ∪ Finset.univ.biUnion (fun i ↦ (Z i).image Subtype.val)

theorem primeSideUnion_card_le {P : Finset ℕ} {e : ℕ}
    (X : Finset {p // p∈P}) (Z : Fin e → Finset {p // p∈P}) :
    (primeSideUnion X Z).card ≤ X.card + ∑ i,(Z i).card := by
  unfold primeSideUnion
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add Finset.card_image_le
  apply (Finset.card_biUnion_le).trans
  exact Finset.sum_le_sum fun i _ ↦ Finset.card_image_le

theorem primeSideUnion_subset {P : Finset ℕ} {e : ℕ}
    (X : Finset {p // p∈P}) (Z : Fin e → Finset {p // p∈P}) :
    primeSideUnion X Z ⊆ P := by
  intro p hp
  simp only [primeSideUnion, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
    Finset.mem_univ, true_and] at hp
  rcases hp with ⟨q,_,rfl⟩ | ⟨i,q,_,rfl⟩ <;> exact q.property

/-- The exact solved-table coverage implication needed by the asymptotic
upper theorem. All cardinalities are actual finite set cardinalities. -/
theorem primeSolvedTable_cover {P A : Finset ℕ} {e M N : ℕ}
    (hprime : ∀ p∈P,p.Prime) (hP : ∀ p∈P,p≤M)
    (hA : ∀ a∈A,(e+1)*M≤a ∧ a≤N)
    (X : Finset {p // p∈P}) (Z : Fin e → Finset {p // p∈P}) (Y : Finset (Fin N))
    (hcover : ∀ a : {a // a∈A}, ∃ x∈X, ∃ z : Fin e → {p // p∈P},
      (∀ i,z i∈Z i) ∧ (primeSolvedTable hprime hP hA).F x a z∈Y) :
    PrimeShiftCovers (e+1) (↑A) (↑(primeSideUnion X Z)) (↑(Y.image Fin.val)) := by
  intro a ha
  obtain ⟨x,hx,z,hz,hy⟩ := hcover ⟨a,ha⟩
  refine ⟨Fin.cons x.val (fun i ↦ (z i).val),?_,((primeSolvedTable hprime hP hA).F x ⟨a,ha⟩ z).val,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [primeSideUnion, hx]
    · simp only [Fin.cons_succ]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_image.mpr ⟨z j,hz j,rfl⟩⟩)
  · exact Finset.mem_image.mpr ⟨_,hy,rfl⟩
  · rw [Fin.sum_univ_succ]
    exact primeSolvedTable_sum hprime hP hA x ⟨a,ha⟩ z

end SharpSparseBases
