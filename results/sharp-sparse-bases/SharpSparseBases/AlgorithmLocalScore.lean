module
public import SharpSparseBases.AlgorithmScore
import Mathlib.Tactic

/-! # Conditional expectation of a bounded-dependency term.
The actual evaluator enumerates only the supported positions, no other
random slots. A mask with C true entries has at most a product of C
alphabet sizes worth of assignments. -/
@[expose] public section
namespace SharpSparseBases.Algorithm

def restrictMask {α : Type} : List Bool → List α → List α
  | true::ms,x::xs=>x::restrictMask ms xs
  | false::ms,_::xs=>restrictMask ms xs
  | _,_=>[]

def supportMask {α : Type} : List Bool → List (List α) → List (List α)
  | true::ms,x::xs=>x::supportMask ms xs
  | false::ms,_::xs=>supportMask ms xs
  | _,_=>[]

private theorem sum_map_constRat {α : Type} (xs : List α) (a : ℚ) :
    (xs.map fun _=>a).sum=(xs.length:ℚ)*a := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp [Nat.cast_add,add_mul,add_comm]

theorem expectation_ignore {α : Type} (score : List α→ℚ) (s : List α)
    (ss : List (List α)) (hs : s≠[]) :
    expectation (fun l=>score l.tail) [] (s::ss) = expectation score [] ss := by
  rw [expectation_average]
  have h (x : α) : expectation (fun l=>score l.tail) [x] ss=expectation score [] ss := by
    simp [expectation]
  simp only [List.nil_append,h,sum_map_constRat]
  have hn : (s.length:ℚ)≠0 := by
    exact_mod_cast List.length_pos_iff.mpr hs |>.ne'
  exact mul_div_cancel_left₀ _ hn

theorem expectation_restrict {α : Type} (score : List α→ℚ) (mask : List Bool)
    (ss : List (List α)) (h : AllNonempty ss) (hlen : mask.length=ss.length) :
    expectation (fun w=>score (restrictMask mask w)) [] ss =
      expectation score [] (supportMask mask ss) := by
  induction mask generalizing ss score with
  | nil=>
    have he : ss=[] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
    subst ss
    simp [expectation_nil,restrictMask,supportMask]
  | cons m ms ih=>
    cases ss with
    | nil=>simp at hlen
    | cons s ss=>
      have hs := h s (by simp)
      have hr : AllNonempty ss := fun a ha=>h a (by simp [ha])
      have hl : ms.length=ss.length := by simpa using hlen
      cases m with
      | false=>
        change expectation (fun w=>score (restrictMask (false::ms) w)) [] (s::ss) =
          expectation score [] (supportMask ms ss)
        rw [expectation_average]
        have he (x : α) : expectation (fun w=>score (restrictMask (false::ms) w)) [x] ss =
            expectation (fun w=>score (restrictMask ms w)) [] ss := by rfl
        simp only [List.nil_append,he,ih score ss hr hl,sum_map_constRat]
        exact mul_div_cancel_left₀ _ (by exact_mod_cast (List.length_pos_iff.mpr hs).ne')
      | true=>
        change expectation (fun w=>score (restrictMask (true::ms) w)) [] (s::ss) =
          expectation score [] (s::supportMask ms ss)
        rw [expectation_average,expectation_average]
        congr 1
        apply congrArg List.sum
        apply List.map_congr_left
        intro x _
        change expectation (fun w=>score (x::restrictMask ms w)) [] ss =
          expectation (fun w=>score (x::w)) [] (supportMask ms ss)
        exact ih (fun w=>score (x::w)) ss hr hl

theorem supportMask_length {α : Type} (m : List Bool) (ss : List (List α)) :
    (supportMask m ss).length ≤ (m.filter id).length := by
  induction m generalizing ss with
  | nil=>simp [supportMask]
  | cons x xs ih=>
    cases ss with
    | nil=>simp [supportMask]
    | cons s ss=>cases x <;> simp [supportMask,ih ss]

theorem supportMask_size {α : Type} (m : List Bool) (ss : List (List α)) (N : ℕ)
    (hN : 1≤N) (h : ∀ s∈ss,s.length≤N) :
    sampleSize (supportMask m ss) ≤ N^(m.filter id).length := by
  induction m generalizing ss with
  | nil=>simp [supportMask,sampleSize]
  | cons x xs ih=>
    cases ss with
    | nil=>simp [supportMask,sampleSize,Nat.one_le_pow _ _ hN]
    | cons s ss=>
      have hh := ih ss (fun s hs=>h s (by simp [hs]))
      cases x with
      | false=>simpa [supportMask] using hh
      | true=>
        simp only [supportMask,sampleSize,List.map_cons,List.prod_cons,List.filter_cons_of_pos,
          id_eq,List.length_cons,pow_succ]
        simpa [mul_comm,sampleSize] using Nat.mul_le_mul (h s (by simp)) hh

end SharpSparseBases.Algorithm
