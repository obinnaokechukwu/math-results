module
public import SharpSparseBases.AlgorithmLocalScore
public import SharpSparseBases.WitnessPrivateDraw
import all SharpSparseBases.WitnessPrivateDraw
import Mathlib.Tactic

/-! # Exact local conditional expectation for dependent alphabets
Every coordinate has an actual finite nonempty conditional support,
singleton for an already fixed draw and its full alphabet otherwise.
Only coordinates in S are enumerated; outside coordinates use an actual
support-valued base solely to evaluate a term that does not depend on them. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
universe u v
variable {I : Type u} {α : I→Type v} [Fintype I] [DecidableEq I]
  [∀ i,DecidableEq (α i)]

abbrev SupportAssignment (F : ∀ i,Finset (α i)) := ∀ i,{a // a∈F i}
abbrev LocalAssignment (F : ∀ i,Finset (α i)) (S : Finset I) :=
  ∀ i : {i // i∈S},{a // a∈F i.val}

def localExtend (F : ∀ i,Finset (α i)) (S : Finset I)
    (base : SupportAssignment F) (l : LocalAssignment F S) : SupportAssignment F :=
  fun i=>if hi : i∈S then l ⟨i,hi⟩ else base i

def splitSupport (F : ∀ i,Finset (α i)) (S : Finset I) :
    SupportAssignment F ≃
      (LocalAssignment F S × (∀ i : {i // i∉S},{a // a∈F i.val})) where
  toFun x := ⟨fun i=>x i.val,fun i=>x i.val⟩
  invFun p i := if hi : i∈S then p.1 ⟨i,hi⟩ else p.2 ⟨i,hi⟩
  left_inv x := by
    funext i
    by_cases h : i∈S <;> simp [h]
  right_inv p := by
    apply Prod.ext
    · funext i
      simp [i.property]
    · funext i
      simp [i.property]

def localFiniteMean (F : ∀ i,Finset (α i)) (S : Finset I)
    (base : SupportAssignment F) (f : SupportAssignment F→ℚ) : ℚ :=
  (∑ l : LocalAssignment F S,f (localExtend F S base l)) /
    Fintype.card (LocalAssignment F S)

omit [∀ i,DecidableEq (α i)] in
theorem localFiniteMean_exact (F : ∀ i,Finset (α i)) (S : Finset I)
    (base : SupportAssignment F) (f : SupportAssignment F→ℚ)
    (hf : ∀ x y,(∀ i∈S,x i=y i)→f x=f y) :
    (localFiniteMean F S base f : ℝ)=
      uniformMean (fun x : SupportAssignment F=>(f x:ℝ)) := by
  classical
  have : Nonempty (∀ i : {i // i∉S},{a // a∈F i.val}) := ⟨fun i=>base i.val⟩
  rw [uniformMean_equiv (splitSupport F S),uniformMean_prod]
  have h (l : LocalAssignment F S) (r : ∀ i : {i // i∉S},{a // a∈F i.val}) :
      f ((splitSupport F S).symm (l,r))=f (localExtend F S base l) := by
    apply hf
    intro i hi
    simp [splitSupport,localExtend,hi]
  simp_rw [h,uniformMean_const]
  unfold localFiniteMean uniformMean
  push_cast
  rfl

omit [Fintype I] [∀ i,DecidableEq (α i)] in
theorem localFinite_assignments_bound (F : ∀ i,Finset (α i)) (S : Finset I) (N : ℕ)
    (h : ∀ i∈S,(F i).card≤N) :
    Fintype.card (LocalAssignment F S)≤N^S.card := by
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _i : {i // i∈S}, N := Finset.prod_le_prod fun i _=>by
      simpa using h i.val i.property
    _ = _ := by simp

end SharpSparseBases.Algorithm
