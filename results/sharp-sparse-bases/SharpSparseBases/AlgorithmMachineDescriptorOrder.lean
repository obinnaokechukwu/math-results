module
public import SharpSparseBases.AlgorithmWeightedIntegerScore
import Mathlib.Tactic

/-! Physical descriptor enumeration may group all row hits, then all
row penalty sites, then all ordered paired marks. This is only a
permutation of the manuscript's literal sum, with every descriptor
retained (including zero penalties). No change to first-max order
or score values. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorOrder
open SharpSparseBases.Algorithm
theorem flatten_heads_tails_perm {α β:Type} (xs:List α) (head:α→β) (tail:α→List β):
    ((xs.map fun x=>head x::tail x).flatten).Perm (xs.map head++(xs.map tail).flatten) :=by
  induction xs with
  | nil=>simp
  | cons a xs ih=>
    simp only [List.map_cons,List.flatten_cons,List.cons_append]
    apply List.Perm.cons
    exact (List.Perm.append_left _ ih).trans (by
      rw [←List.append_assoc,←List.append_assoc]
      exact (List.Perm.append_right _ (List.perm_append_comm)))

def jhits {N C R b:ℕ} (g k:ℕ) (I:Fin R→Finset (Fin N)) (_marks:Fin R→Fin N→Finset (Fin C)):
    List (CoefficientTerm (ColumnToken b N)):=
  List.ofFn fun x=>hitScoreTerm (I x) k ((g:ℚ)*k)
def jpenalty {N C R b:ℕ} (g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)):
    List (CoefficientTerm (ColumnToken b N)):=
  (List.ofFn fun x=>scaleTerms (-((g:ℚ)*k)) (penaltyTerms k (I x) (marks x))).flatten
def jterms {N C R b:ℕ} (g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)):
    List (CoefficientTerm (ColumnToken b N)):=
  jhits g k I marks++jpenalty g k I marks
theorem jterms_perm {N C R b:ℕ} (g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)):
    (Jterms (b:=b) g k I marks).Perm (jterms g k I marks) :=by
  have h:=flatten_heads_tails_perm (List.ofFn fun x:Fin R=>x)
    (fun x=>hitScoreTerm (b:=b) (I x) k ((g:ℚ)*k))
    (fun x=>scaleTerms (-((g:ℚ)*k)) (penaltyTerms (b:=b) k (I x) (marks x)))
  simpa [Jterms,JrowTerms,jterms,jhits,jpenalty,List.map_ofFn,Function.comp_def] using h

def terms {N C R:ℕ} (b g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)):
    List (CoefficientTerm (ColumnToken b N)):=
  scaleTerms ((2*WeightedIntegerScore.Knum b k I marks:ℤ):ℚ) (jterms g k I marks)++
  scaleTerms ((-WeightedIntegerScore.Jnum b g k I marks:ℤ):ℚ) (Kterms k I marks)
theorem terms_perm {N C R:ℕ} (b g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)):
    (WeightedIntegerScore.terms b g k I marks).Perm (terms b g k I marks) :=by
  unfold WeightedIntegerScore.terms terms scaleTerms
  exact List.Perm.append_right _ ((jterms_perm g k I marks).map _)
theorem evalScore_perm {α:Type} {xs ys:List (CoefficientTerm α)}
    (h:xs.Perm ys) (pre:List α) (ss:List (List α)):
    evalScore xs pre ss=evalScore ys pre ss:=by
  unfold evalScore
  exact (h.map _).sum_eq
theorem score_exact {N C R:ℕ} (hN:0<N) (b g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (pre:List (ColumnToken b N)) (ss:List (List (ColumnToken b N))):
    evalScore (terms b g k I marks) pre ss=(N:ℚ)^b*evalScore (signedTerms b g k I marks) pre ss:=by
  rw [←evalScore_perm (terms_perm b g k I marks),WeightedIntegerScore.score_exact _ _ _ _ _ hN]
theorem score_order {N C R:ℕ} (hN:0<N) (b g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (pre₁ pre₂:List (ColumnToken b N)) (ss:List (List (ColumnToken b N))):
    evalScore (terms b g k I marks) pre₁ ss≤evalScore (terms b g k I marks) pre₂ ss ↔
      evalScore (signedTerms b g k I marks) pre₁ ss≤evalScore (signedTerms b g k I marks) pre₂ ss:=by
  rw [score_exact hN,score_exact hN]
  exact mul_le_mul_iff_right₀ (by positivity)
theorem integral {N C R:ℕ} (b g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)):
    WeightedIntegerScore.integral (terms b g k I marks):=by
  intro t ht
  exact WeightedIntegerScore.terms_integral b g k I marks t ((terms_perm b g k I marks).mem_iff.mpr ht)
theorem denominators {N C R:ℕ} (b g k:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)):
    (terms b g k I marks).map (fun t=>t.multiplier.den)=List.replicate (terms b g k I marks).length 1:=
  WeightedIntegerScore.denominator_words _ (integral b g k I marks)
end SharpSparseBases.Algorithm.Binary.DescriptorOrder
