module
public import SharpSparseBases.AlgorithmTwoMultinomial
public import SharpSparseBases.AlgorithmChoices
import Mathlib.Tactic

/-! # Actual weighted multiplicity expansion.
A single shared multiplicity at each column is chosen before multiplying
the completed local factors. This semantic sum is not executed by the
truncated coefficient DP. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators

def weightedMultiplicityFactor (l : ℕ) (F : ℕ→Factor) : Factor :=
  (List.range (l+1)).flatMap fun i=>(F i).map fun m=>(i::m.1,factorialWeight l i*m.2)

private theorem list_sum_flatMap {A B : Type*} (xs : List A) (f : A→List B) (g : B→ℕ) :
    ((xs.flatMap f).map g).sum=(xs.map fun x=>((f x).map g).sum).sum := by
  induction xs with
  | nil=>rfl
  | cons a as ih=>simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

private theorem list_sum_mul {A : Type*} (xs : List A) (w : ℕ) (f : A→ℕ) :
    (xs.map fun x=>w*f x).sum=w*(xs.map f).sum := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp [ih,Nat.mul_add]

private theorem list_sum_finset_comm {A B : Type*} [Fintype B]
    (xs : List A) (f : A→B→ℕ) :
    (xs.map fun x=>∑ b : B,f x b).sum=∑ b : B,(xs.map fun x=>f x b).sum := by
  induction xs with
  | nil=>simp
  | cons a as ih=>simp only [List.map_cons,List.sum_cons,ih]; rw [Finset.sum_add_distrib]

/-- Dispatch the first exponent to the chosen multiplicity, then the
remaining exponent coordinates to the local completed factor. -/
theorem weightedMultiplicity_convolve (l t : ℕ) (F : ℕ→Factor) (q : Degree)
    (g : Degree→ℕ) :
    convolve (weightedMultiplicityFactor l F) (t::q) g =
      ∑ i : Fin (l+1),if i.val≤t then
        factorialWeight l i.val*convolve (F i.val) q (fun z=>g ((t-i.val)::z)) else 0 := by
  classical
  unfold convolve weightedMultiplicityFactor
  rw [list_sum_flatMap]
  simp only [List.map_map,Function.comp_def]
  have hr : List.range (l+1)=List.ofFn (fun i : Fin (l+1)=>i.val) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      rw [List.getElem_range,List.getElem_ofFn]
  rw [hr,List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val≤t
  · rw [ite_eq_left hi]
    rw [←list_sum_mul]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    cases h : subtractDegree q p.1 <;> simp [subtractDegree,hi,h,Nat.mul_assoc]
  · simp [subtractDegree,hi]

/-- Semantic coefficient of the actual denominator-cleared factors is
the sum over multiplicity vectors of total remaining draw count t. -/
theorem weightedMultiplicity_expansion {N : ℕ} (l t : ℕ) (F : Fin N→ℕ→Factor) (q : Degree) :
    expansionCoeff (List.ofFn fun j=>weightedMultiplicityFactor l (F j)) (t::q) =
      ∑ i : Fin N→Fin (l+1),
        if (∑ j,(i j).val)=t then
          (∏ j,factorialWeight l (i j).val)*
          expansionCoeff (List.ofFn fun j=>F j (i j).val) q else 0 := by
  classical
  induction N generalizing t q with
  | zero =>
    have hfun (i : Fin 0→Fin (l+1)) : (∑ j,(i j).val)=0 := by simp
    simp only [List.ofFn_zero,expansionCoeff,List.all_cons,Finset.sum_empty,
      Finset.univ_eq_empty,Finset.prod_empty,one_mul]
    by_cases ht : t=0
    · subst t; simp
    · simp [ht,Ne.symm ht]
  | succ N ih =>
    rw [List.ofFn_succ,expansionCoeff_cons,weightedMultiplicity_convolve]
    let term (i : Fin (N+1)→Fin (l+1)) :=
      if (∑ j,(i j).val)=t then
        (∏ j,factorialWeight l (i j).val)*
        expansionCoeff (List.ofFn fun j=>F j (i j).val) q else 0
    change _=∑ a,term a
    have hR : (∑ a : Fin (N+1)→Fin (l+1),term a)=
        ∑ p : Fin (l+1) × (Fin N→Fin (l+1)),term (Fin.cons p.1 p.2) := by
      apply Fintype.sum_equiv (finConsEquiv N (Fin (l+1)))
      intro a
      congr 1
      funext j
      refine Fin.cases ?_ (fun k=>?_) j <;> simp [finConsEquiv]
    rw [hR,←Finset.univ_product_univ,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    unfold term
    simp only [Fin.sum_univ_succ,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,List.ofFn_succ]
    by_cases hi : i.val≤t
    · rw [ite_eq_left hi]
      unfold convolve
      -- distribute the factor against the actual local terms;
      -- each admissible remainder invokes the inductive coefficient formula.
      let localCoeff (m : Monomial) : ℕ := match subtractDegree q m.1 with
            | none=>0
            | some z=>m.2*expansionCoeff (List.ofFn fun j=>weightedMultiplicityFactor l (F j.succ)) ((t-i.val)::z)
      have he (m : Monomial) : localCoeff m =
          ∑ a : Fin N→Fin (l+1),if (∑ j,(a j).val)=t-i.val then
            (∏ j,factorialWeight l (a j).val)*
              (match subtractDegree q m.1 with
                | none=>0
                | some z=>m.2*expansionCoeff (List.ofFn fun j=>F j.succ (a j).val) z) else 0 := by
        unfold localCoeff
        cases h : subtractDegree q m.1 with
        | none=>simp
        | some z=>
          simp only
          rw [ih (t-i.val) (fun j=>F j.succ) z]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          split <;> simp_all
          ring
      -- finite sum interchange, preserving the same local choice
      change factorialWeight l i.val*((F 0 i.val).map localCoeff).sum=_
      rw [show localCoeff = (fun m=>∑ a : Fin N→Fin (l+1),if (∑ j,(a j).val)=t-i.val then
            (∏ j,factorialWeight l (a j).val)*
              (match subtractDegree q m.1 with
                | none=>0
                | some z=>m.2*expansionCoeff (List.ofFn fun j=>F j.succ (a j).val) z) else 0) from funext he]
      rw [list_sum_finset_comm]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      have hcond : (∑ j,(a j).val)=t-i.val ↔ i.val+∑ j,(a j).val=t := by omega
      by_cases hc : (∑ j,(a j).val)=t-i.val
      · rw [ite_eq_left (hcond.mp hc)]
        simp only [hc,ite_true]
        rw [list_sum_mul]
        rw [expansionCoeff_cons]
        unfold convolve
        rw [Nat.mul_assoc]
        congr 2
      · rw [ite_eq_right (mt hcond.mpr hc)]
        simp [hc]
    · rw [ite_eq_right hi]
      symm
      apply Finset.sum_eq_zero
      intro a _
      have hn : i.val+∑ j,(a j).val≠t := by omega
      simp [hn]

end SharpSparseBases.Algorithm
