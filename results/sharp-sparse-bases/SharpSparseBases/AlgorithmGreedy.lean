module
public import SharpSparseBases.AlgorithmConditional
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic

/-! # Conditional-expectation selection

Selection is a deterministic list fold choosing the first maximizer.
The expectation specification enumerates completions only for proof. -/

@[expose] public section
namespace SharpSparseBases.Algorithm

def argmax {α : Type*} (score : α → ℚ) : List α → Option α
  | [] => none
  | x :: xs =>
    match argmax score xs with
    | none => some x
    | some y => if score y ≤ score x then some x else some y

theorem argmax_some {α : Type*} (score : α → ℚ) {xs : List α}
    (h : xs ≠ []) : ∃ x, argmax score xs = some x := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    cases hm : argmax score xs with
    | none => exact ⟨x,by rw [argmax,hm]⟩
    | some y =>
      by_cases hle : score y ≤ score x
      · exact ⟨x,by rw [argmax,hm]; simp [hle]⟩
      · exact ⟨y,by rw [argmax,hm]; simp [hle]⟩

theorem argmax_mem_max {α : Type*} (score : α → ℚ) {xs : List α} {x : α}
    (h : argmax score xs = some x) :
    x ∈ xs ∧ ∀ y ∈ xs, score y ≤ score x := by
  induction xs generalizing x with
  | nil => simp [argmax] at h
  | cons y ys ih =>
    cases hm : argmax score ys with
    | none =>
      have he : ys = [] := by
        by_contra hne
        obtain ⟨z,hz⟩ := argmax_some score hne
        simp [hm] at hz
      subst ys
      simp [argmax] at h
      subst x
      simp
    | some z =>
      have hz := ih hm
      by_cases hle : score z ≤ score y
      · rw [argmax,hm] at h
        simp [hle] at h
        subst x
        refine ⟨by simp,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact le_rfl
        · exact (hz.2 a ha).trans hle
      · rw [argmax,hm] at h
        simp [hle] at h
        subst x
        refine ⟨List.mem_cons_of_mem _ hz.1,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact le_of_lt (lt_of_not_ge hle)
        · exact hz.2 a ha


def draws {α : Type*} : List (List α) → List (List α)
  | [] => [[]]
  | s :: ss => s.flatMap fun x => (draws ss).map (x :: ·)

def sampleSize {α : Type*} (ss : List (List α)) : ℕ :=
  (ss.map List.length).prod

theorem draws_length {α : Type*} (ss : List (List α)) :
    (draws ss).length = sampleSize ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [draws,sampleSize,List.length_flatMap,ih,List.sum_replicate]

def AllNonempty {α : Type*} (ss : List (List α)) : Prop :=
  ∀ s ∈ ss, s ≠ []

theorem sampleSize_pos {α : Type*} {ss : List (List α)}
    (h : AllNonempty ss) : 0 < sampleSize ss := by
  induction ss with
  | nil => simp [sampleSize]
  | cons s ss ih =>
    change 0 < s.length * sampleSize ss
    exact Nat.mul_pos (List.length_pos_iff.mpr (h s (by simp)))
      (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))

def expectation {α : Type*} (score : List α → ℚ)
    (pre : List α) (ss : List (List α)) : ℚ :=
  ((draws ss).map fun xs => score (pre ++ xs)).sum / (sampleSize ss : ℚ)

private theorem sum_map_le_const' {α : Type*} (l : List α) (f : α → ℚ) (c : ℚ)
    (h : ∀ x ∈ l, f x ≤ c) :
    (l.map f).sum ≤ (l.length : ℚ) * c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (by simp)
    have ht := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

private theorem sum_map_div' {α : Type*} (l : List α) (f : α → ℚ) (d : ℚ) :
    ((l.map f).sum / d) = (l.map fun x => f x / d).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons,List.sum_cons,add_div,ih]

private theorem sum_flatMapRat {α β : Type*} (l : List α) (f : α → List β) (g : β → ℚ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

theorem expectation_nil {α : Type*} (score : List α → ℚ) (pre : List α) :
    expectation score pre [] = score pre := by simp [expectation,draws,sampleSize]

theorem expectation_average {α : Type*} (score : List α → ℚ)
    (pre s : List α) (ss : List (List α)) :
    expectation score pre (s::ss) =
      ((s.map fun x => expectation score (pre ++ [x]) ss).sum) / (s.length : ℚ) := by
  unfold expectation
  simp only [draws,sum_flatMapRat,List.map_map,Function.comp_def,List.append_assoc,
    List.singleton_append,sampleSize,List.map_cons,List.prod_cons,Nat.cast_mul]
  rw [div_mul_eq_div_div_swap,sum_map_div']

theorem expectation_le_max {α : Type*} (score : List α → ℚ)
    (pre s : List α) (ss : List (List α)) {x : α}
    (h : argmax (fun x => expectation score (pre ++ [x]) ss) s = some x) :
    expectation score pre (s::ss) ≤ expectation score (pre ++ [x]) ss := by
  have hm := argmax_mem_max _ h
  have hp : 0 < (s.length : ℚ) := by
    exact_mod_cast List.length_pos_iff.mpr (by intro he; rw [he] at hm; simp at hm)
  rw [expectation_average,div_le_iff₀ hp]
  rw [mul_comm]
  exact sum_map_le_const' _ _ _ hm.2

/-- Each supplied evaluator is linked to the exact expectation in its
particular source instantiation. -/
def select {α : Type*} (evaluate : List α → List (List α) → ℚ)
    (pre : List α) : List (List α) → Option (List α)
  | [] => some pre
  | s :: ss =>
    match argmax (fun x => evaluate (pre ++ [x]) ss) s with
    | none => none
    | some x => select evaluate (pre ++ [x]) ss

theorem select_preserves {α : Type*} (score : List α → ℚ)
    (evaluate : List α → List (List α) → ℚ)
    (heval : ∀ pre ss, AllNonempty ss → evaluate pre ss = expectation score pre ss)
    (pre : List α) (ss : List (List α)) (hne : AllNonempty ss) :
    ∃ result, select evaluate pre ss = some result ∧
      result ∈ (draws ss).map (pre ++ ·) ∧
      expectation score pre ss ≤ score result := by
  induction ss generalizing pre with
  | nil =>
    exact ⟨pre,rfl,by simp [draws],by simp [expectation_nil]⟩
  | cons s ss ih =>
    have ht : AllNonempty ss := fun t ht => hne t (List.mem_cons_of_mem _ ht)
    obtain ⟨x,hx⟩ := argmax_some (fun x => evaluate (pre ++ [x]) ss) (hne s (by simp))
    have hxM := argmax_mem_max _ hx
    obtain ⟨res,hr,hmem,hbound⟩ := ih (pre ++ [x]) ht
    refine ⟨res,?_,?_,?_⟩
    · simp only [select,hx,hr]
    · obtain ⟨rest,hrest,hres⟩ := List.mem_map.mp hmem
      refine List.mem_map.mpr ⟨x::rest,?_,?_⟩
      · exact List.mem_flatMap.mpr ⟨x,hxM.1,List.mem_map.mpr ⟨rest,hrest,rfl⟩⟩
      · simpa only [List.append_assoc,List.singleton_append] using hres
    · have hEq : (fun x => evaluate (pre ++ [x]) ss) =
          (fun x => expectation score (pre ++ [x]) ss) := funext fun y => heval _ _ ht
      rw [hEq] at hx
      exact (expectation_le_max _ _ _ _ hx).trans hbound

end SharpSparseBases.Algorithm
