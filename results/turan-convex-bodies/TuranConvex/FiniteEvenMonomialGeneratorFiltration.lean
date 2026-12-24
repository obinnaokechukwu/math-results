module
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators

namespace TuranConvex

/-- A finite generator set for every even monomial of degree at most
2m. The resulting spans are monotone in m, and each eligible monomial
lies in its exact span. The monomial evaluation map M may have relations. -/
public theorem finite_even_monomial_generator_filtration
    {V K : Type*} [Field K] [AddCommGroup V] [Module K V]
    (d : ℕ) (M : (Fin d → ℕ) → V) :
    ∃ s : ℕ → Finset V,
      (∀ m, ∀ v ∈ s m, ∃ a : Fin d → ℕ,
        (∑ i,a i)≤2*m ∧ Even (∑ i,a i) ∧ v=M a) ∧
      (∀ m, ∀ a : Fin d → ℕ, (∑ i,a i)≤2*m →
        Even (∑ i,a i) → M a ∈ s m) ∧
      Monotone (fun m => Submodule.span K (↑(s m) : Set V)) := by
  classical
  let t (m : ℕ) :=
    (Finset.univ : Finset (Fin d → Fin (2*m+1))).filter
      (fun a => (∑ i, (a i).val)≤2*m ∧ Even (∑ i, (a i).val))
  let s (m : ℕ) : Finset V := (t m).image (fun a => M (fun i => (a i).val))
  have hmem (m : ℕ) (v : V) (hv : v∈s m) :
      ∃ a : Fin d → ℕ, (∑ i,a i)≤2*m ∧ Even (∑ i,a i) ∧ v=M a := by
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hv
    have h := (Finset.mem_filter.mp ha).2
    exact ⟨fun i => (a i).val,h.1,h.2,he.symm⟩
  have hcover (m : ℕ) (a : Fin d → ℕ) (ha : (∑ i,a i)≤2*m)
      (he : Even (∑ i,a i)) : M a ∈ s m := by
    let b (i : Fin d) : Fin (2*m+1) :=
      ⟨a i, lt_of_le_of_lt ((Finset.single_le_sum (fun j _ => Nat.zero_le (a j))
        (Finset.mem_univ i)).trans ha) (Nat.lt_succ_self _)⟩
    have hb : b∈t m := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,he⟩
    exact Finset.mem_image.mpr ⟨b,hb,rfl⟩
  refine ⟨s,hmem,hcover,?_⟩
  intro m n hmn
  apply Submodule.span_mono
  intro v hv
  obtain ⟨a,ha,he,rfl⟩ := hmem m v hv
  exact hcover n a (ha.trans (Nat.mul_le_mul_left 2 hmn)) he

end TuranConvex
