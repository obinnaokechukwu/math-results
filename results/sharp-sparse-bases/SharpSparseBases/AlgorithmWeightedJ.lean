module
public import SharpSparseBases.AlgorithmWeightedPenalty
import all SharpSparseBases.WeightedGreedy
import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.Algorithm
open WeightedGreedy WeightedMarked

def scaleTerm {α : Type} (a : ℚ) (t : CoefficientTerm α) : CoefficientTerm α :=
  { t with multiplier := a*t.multiplier }

def scaleTerms {α : Type} (a : ℚ) (ts : List (CoefficientTerm α)) := ts.map (scaleTerm a)

theorem realizedScore_append {α : Type} (xs ys : List (CoefficientTerm α)) (word : List α) :
    realizedScore (xs++ys) word = realizedScore xs word+realizedScore ys word := by
  simp [realizedScore,List.sum_append]

theorem realizedScore_scale {α : Type} (a : ℚ) (xs : List (CoefficientTerm α)) (word : List α) :
    realizedScore (scaleTerms a xs) word = a*realizedScore xs word := by
  induction xs with
  | nil => simp [scaleTerms,realizedScore]
  | cons x xs ih =>
    unfold scaleTerms at *
    simp only [List.map_cons,realizedScore,List.sum_cons,scaleTerm] at *
    rw [ih]
    ring

def JrowTerms {C N b : ℕ} (g k : ℕ) (I : Finset (Fin N))
    (marks : Fin N→Finset (Fin C)) : List (CoefficientTerm (ColumnToken b N)) :=
  hitScoreTerm I k ((g:ℚ)*k) :: scaleTerms (-((g:ℚ)*k)) (penaltyTerms k I marks)

def Jterms {R C N b : ℕ} (g k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) : List (CoefficientTerm (ColumnToken b N)) :=
  (List.ofFn fun x=>JrowTerms g k (I x) (marks x)).flatten

theorem JrowTerms_realized {C N b : ℕ} (g k : ℕ) (I : Finset (Fin N))
    (marks : Fin N→Finset (Fin C)) (Y : WeightedMarked.Sample N b) :
    (realizedScore (JrowTerms g k I marks) (tokenWord Y) : ℝ) =
      (g:ℝ)*k*∑ D∈witnessSets b k,indicator (success I Y D)*(1-(badPairs marks Y D).card) := by
  rw [JrowTerms,show (hitScoreTerm (b:=b) I k ((g:ℚ)*k) ::
    scaleTerms (-((g:ℚ)*k)) (penaltyTerms k I marks)) =
    [hitScoreTerm I k ((g:ℚ)*k)] ++ scaleTerms (-((g:ℚ)*k)) (penaltyTerms k I marks) from rfl,
    realizedScore_append,realizedScore_scale]
  push_cast
  have h : (realizedScore [hitScoreTerm (b:=b) I k ((g:ℚ)*k)] (tokenWord Y) : ℝ) =
     (g:ℝ)*k * ∑ D∈witnessSets b k,indicator (success I Y D) := by
    simp only [realizedScore,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Rat.cast_mul]
    rw [show (hitScoreTerm (b:=b) I k ((g:ℚ)*k)).multiplier=(g:ℚ)*k from rfl]
    push_cast
    rw [show (hitScoreTerm (b:=b) I k ((g:ℚ)*k)).query=[k,0] from rfl,hitScoreTerm_realized]
  rw [h,penaltyTerms_realized]
  simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib]
  ring

theorem Jterms_realized {R C N b : ℕ} (g k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (Y : WeightedMarked.Sample N b) :
    (realizedScore (Jterms g k I marks) (tokenWord Y) : ℝ) = Jprime g k I marks Y := by
  rw [Jterms,realizedScore_flatten,List.map_ofFn,List.sum_ofFn]
  push_cast
  simp_rw [Function.comp_apply,JrowTerms_realized]
  rw [Jprime,Finset.mul_sum]

theorem penaltyTerms_length {N C b : ℕ} (k : ℕ) (I : Finset (Fin N))
    (marks : Fin N→Finset (Fin C)) :
    (penaltyTerms (b:=b) k I marks).length=b*b*N*N := by
  simp [penaltyTerms,List.length_flatten,List.map_ofFn,List.sum_ofFn,Finset.sum_const]
  ring

theorem Jterms_length {R C N b : ℕ} (g k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) :
    (Jterms (b:=b) g k I marks).length = R*(1+b*b*N*N) := by
  simp [Jterms,JrowTerms,scaleTerms,List.length_flatten,List.map_ofFn,List.sum_ofFn,
    penaltyTerms_length,Finset.sum_const,add_comm]

end SharpSparseBases.Algorithm
