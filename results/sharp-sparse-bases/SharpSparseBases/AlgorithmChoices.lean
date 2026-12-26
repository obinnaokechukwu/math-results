module
public import SharpSparseBases.AlgorithmScore
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators

/-! # Exact finite selection semantics of coefficient extraction -/

@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.Algorithm

/-- Weight of one literal selection of a term from each factor. -/
def choiceCoeff : List Monomial → Degree → ℕ
  | [], q => zeroCoeff q
  | (a,c)::rest, q =>
    match subtractDegree q a with
    | none => 0
    | some z => c * choiceCoeff rest z

def finConsEquiv (b : ℕ) (A : Type*) : (Fin (b+1) → A) ≃ A × (Fin b → A) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv p := by obtain ⟨a,f⟩ := p; simp

theorem expansionCoeff_choices {b m : ℕ} (terms : Fin b → Fin m → Monomial) (q : Degree) :
    expansionCoeff (List.ofFn fun i => List.ofFn (terms i)) q =
      ∑ choice : Fin b → Fin m, choiceCoeff (List.ofFn fun i => terms i (choice i)) q := by
  classical
  induction b generalizing q with
  | zero => simp [expansionCoeff,choiceCoeff,zeroCoeff]
  | succ b ih =>
    rw [List.ofFn_succ,expansionCoeff_cons]
    let f (a : Fin m × (Fin b→Fin m)) :=
      choiceCoeff (terms 0 a.1 :: List.ofFn (fun i => terms i.succ (a.2 i))) q
    have he : (∑ choice : Fin (b+1) → Fin m,
      choiceCoeff (List.ofFn fun i => terms i (choice i)) q) = ∑ a, f a := by
      apply Fintype.sum_equiv (finConsEquiv b (Fin m))
      intro a
      simp [List.ofFn_succ,finConsEquiv,f]
    rw [he,←Finset.univ_product_univ,Finset.sum_product]
    unfold convolve
    rw [List.map_ofFn,List.sum_ofFn]
    apply Finset.sum_congr rfl
    intro a _
    cases ha : terms 0 a with
    | mk e c =>
      simp only [Function.comp_def,ha,f,choiceCoeff]
      cases hs : subtractDegree q e with
      | none => simp
      | some z =>
        change c * expansionCoeff (List.ofFn fun i => List.ofFn (terms i.succ)) z =
          ∑ j : Fin b → Fin m, c * choiceCoeff (List.ofFn fun i => terms i.succ (j i)) z
        rw [←Finset.mul_sum,ih]

/-- When exponents have two coordinates, repeated subtraction identifies
the sum of the chosen exponents, with no approximation in the weights. -/
theorem choiceCoeff_two (terms : List (ℕ × ℕ × ℕ)) (k l : ℕ) :
    choiceCoeff (terms.map fun t => ([t.1,t.2.1],t.2.2)) [k,l] =
      if (terms.map Prod.fst).sum = k ∧ (terms.map (fun t => t.2.1)).sum = l
      then (terms.map fun t => t.2.2).prod else 0 := by
  induction terms generalizing k l with
  | nil =>
    by_cases hk : k=0 <;> by_cases hl : l=0 <;> simp [choiceCoeff,zeroCoeff,hk,hl,Ne.symm]
  | cons a as ih =>
    obtain ⟨i,j,w⟩ := a
    simp only [List.map_cons,choiceCoeff,subtractDegree,Option.map_some,List.sum_cons,List.prod_cons]
    by_cases hi : i ≤ k
    · rw [ite_eq_left hi]
      by_cases hj : j ≤ l
      · rw [ite_eq_left hj]
        change w * choiceCoeff (List.map (fun t : ℕ × ℕ × ℕ => ([t.1,t.2.1],t.2.2)) as)
          [k-i,l-j] = _
        rw [ih]
        have he : (List.map Prod.fst as).sum = k-i ∧
            (List.map (fun t => t.2.1) as).sum = l-j ↔
            i + (List.map Prod.fst as).sum = k ∧
            j + (List.map (fun t => t.2.1) as).sum = l := by omega
        by_cases h : i + (List.map Prod.fst as).sum = k ∧
            j + (List.map (fun t => t.2.1) as).sum = l
        · rw [ite_eq_left h,ite_eq_left (he.mpr h)]
        · simp [h,mt he.mp h]
      · rw [ite_eq_right hj]
        have hn : ¬(i + (List.map Prod.fst as).sum = k ∧
            j + (List.map (fun t => t.2.1) as).sum = l) := by omega
        simp [hn]
    · rw [ite_eq_right hi]
      have hn : ¬(i + (List.map Prod.fst as).sum = k ∧
          j + (List.map (fun t => t.2.1) as).sum = l) := by omega
      simp [hn]

theorem expansionCoeff_twoChoices {b m : ℕ}
    (terms : Fin b → Fin m → ℕ × ℕ × ℕ) (k l : ℕ) :
    expansionCoeff (List.ofFn fun i => List.ofFn (fun a =>
      ([(terms i a).1,(terms i a).2.1],(terms i a).2.2))) [k,l] =
    ∑ choice : Fin b → Fin m,
      if (∑ i, (terms i (choice i)).1) = k ∧
          (∑ i,(terms i (choice i)).2.1) = l
      then ∏ i,(terms i (choice i)).2.2 else 0 := by
  rw [expansionCoeff_choices]
  apply Finset.sum_congr rfl
  intro a _
  have h := choiceCoeff_two (List.ofFn fun i => terms i (a i)) k l
  simpa only [List.map_ofFn,Function.comp_def,List.sum_ofFn,List.prod_ofFn] using h

end SharpSparseBases.Algorithm
