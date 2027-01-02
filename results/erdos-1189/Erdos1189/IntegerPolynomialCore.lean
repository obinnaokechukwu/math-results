module
public import Erdos1189.IntegerEnumeration
public import Erdos1189.ReciprocalWeight
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- Maximum modulus on a finite roster; empty roster defaults to zero. -/
noncomputable def modulusMaximum (S : Finset ℕ) : ℕ :=
  if h:S.Nonempty then S.max' h else 0

theorem modulusMaximum_mem (S : Finset ℕ) (h : S.Nonempty) : modulusMaximum S∈S := by
  rw [modulusMaximum,dite_eq_left h]
  exact Finset.max'_mem _ _

theorem modulusMaximum_le_iff (S : Finset ℕ) (x : ℕ) :
    modulusMaximum S≤x ↔ ∀ n∈S,n≤x := by
  unfold modulusMaximum
  split
  · exact Finset.max'_le_iff S _
  · rename_i h
    have he : S=∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [he]

noncomputable def minOrZero {α : Type*} [LinearOrder α] [Zero α] (S : Finset α) : α :=
  if h:S.Nonempty then S.min' h else 0

noncomputable def maxOrZero {α : Type*} [LinearOrder α] [Zero α] (S : Finset α) : α :=
  if h:S.Nonempty then S.max' h else 0

theorem minOrZero_mem {α : Type*} [LinearOrder α] [Zero α] (S : Finset α) (h:S.Nonempty) :
    minOrZero S∈S := by rw [minOrZero,dite_eq_left h]; exact Finset.min'_mem _ _

theorem maxOrZero_mem {α : Type*} [LinearOrder α] [Zero α] (S : Finset α) (h:S.Nonempty) :
    maxOrZero S∈S := by rw [maxOrZero,dite_eq_left h]; exact Finset.max'_mem _ _

theorem minOrZero_le {α : Type*} [LinearOrder α] [Zero α] (S : Finset α) (x:α) (hx:x∈S) :
    minOrZero S≤x := by
  rw [minOrZero,dite_eq_left ⟨x,hx⟩]
  exact Finset.min'_le _ _ hx

theorem le_maxOrZero {α : Type*} [LinearOrder α] [Zero α] (S : Finset α) (x:α) (hx:x∈S) :
    x≤maxOrZero S := by
  rw [maxOrZero,dite_eq_left ⟨x,hx⟩]
  exact Finset.le_max' _ _ hx

noncomputable def exponentPair (S : Finset ℕ) : ℕ×ℚ :=
  (modulusMaximum S,reciprocalWeight S)

/-- Generalized polynomial with natural u-exponents and rational v-exponents.
The finite support is a literal exponent pair roster, and the coefficient
counts distinct sets, not distinct covering assignments. -/
noncomputable def qPolynomial (k : ℕ) : (ℕ×ℚ)→₀ℕ :=
  ∑ S∈irreducibleRoster k,Finsupp.single (exponentPair S) 1

theorem qPolynomial_apply (k : ℕ) (e : ℕ×ℚ) :
    qPolynomial k e = ((irreducibleRoster k).filter fun S=>exponentPair S=e).card := by
  classical
  rw [qPolynomial,sum_apply]
  simp [Finsupp.single_apply,eq_comm]

theorem qPolynomial_support (k : ℕ) :
    (qPolynomial k).support=(irreducibleRoster k).image exponentPair := by
  classical
  ext e
  rw [Finsupp.mem_support_iff,qPolynomial_apply,Finset.mem_image]
  constructor
  · intro h
    obtain ⟨S,hS⟩:=Finset.card_ne_zero.mp h
    exact ⟨S,(Finset.mem_filter.mp hS).1,(Finset.mem_filter.mp hS).2⟩
  · rintro ⟨S,hS,he⟩
    exact Finset.card_ne_zero.mpr ⟨S,Finset.mem_filter.mpr ⟨hS,he⟩⟩

noncomputable def enumeratedI (k : ℕ) : ℕ := (irreducibleRoster k).card

noncomputable def enumeratedm (k : ℕ) : ℕ :=
  minOrZero ((irreducibleRoster k).image modulusMaximum)

noncomputable def enumeratedM (k : ℕ) : ℕ :=
  maxOrZero ((irreducibleRoster k).image modulusMaximum)

noncomputable def enumeratedR (k : ℕ) : ℚ :=
  maxOrZero ((irreducibleRoster k).image reciprocalWeight)

/-- These are the four readbacks (evaluation at one, orders and degrees)
with no multiplicity loss from repeated exponents. -/
theorem exact_polynomial_readback (k : ℕ) :
    enumeratedI k = (∑ e∈(qPolynomial k).support,qPolynomial k e) ∧
    enumeratedm k = minOrZero ((qPolynomial k).support.image Prod.fst) ∧
    enumeratedM k = maxOrZero ((qPolynomial k).support.image Prod.fst) ∧
    enumeratedR k = maxOrZero ((qPolynomial k).support.image Prod.snd) := by
  rw [qPolynomial_support]
  refine ⟨?_,?_,?_,?_⟩
  · unfold enumeratedI
    rw [Finset.card_eq_sum_card_image exponentPair]
    exact Finset.sum_congr rfl fun e he=>(qPolynomial_apply k e).symm
  · simp [enumeratedm,Finset.image_image,Function.comp_def,exponentPair]
  · simp [enumeratedM,Finset.image_image,Function.comp_def,exponentPair]
  · simp [enumeratedR,Finset.image_image,Function.comp_def,exponentPair]

end Erdos1189
