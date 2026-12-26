module
public import SharpSparseBases.AlgorithmScore
import Mathlib.Tactic

/-! # Denominator-cleared exact score comparisons.
All source coefficient terms share the same conditional-support denominator.
Clear their literal rational multipliers by products of the other
denominators (no division). A signed score is the difference of two
nonnegative integer accumulators. Comparing two candidates with identical
remaining supports requires only additions and a nonnegative comparison. -/
@[expose] public section
namespace SharpSparseBases.Algorithm

def multiplierDen {α : Type} (ts : List (CoefficientTerm α)) : ℕ :=
  (ts.map fun t=>t.multiplier.den).prod

def clearedTerms {α : Type} : List (CoefficientTerm α)→List (ℤ×CoefficientTerm α)
  | []=>[]
  | t::ts=>(t.multiplier.num*(multiplierDen ts:ℤ),t)::
    (clearedTerms ts).map fun p=>(p.1*t.multiplier.den,p.2)

def coefficientCount {α : Type} (t : CoefficientTerm α) (pre : List α)
    (ss : List (List α)) : ℕ :=
  conditionalNumerator (sampleOf t.factors pre ss) t.caps t.query

theorem coefficientCount_value {α : Type} (t : CoefficientTerm α) (pre : List α)
    (ss : List (List α)) :
    evalCoefficient t.factors t.caps t.query pre ss=
      (coefficientCount t pre ss:ℚ)/(sampleSize ss:ℚ) := by
  rw [evalCoefficient,conditionalCoefficient,coefficientCount,denominator_sampleOf]

def numeratorSum {α : Type} (ts : List (ℤ×CoefficientTerm α)) (pre : List α)
    (ss : List (List α)) : ℤ :=
  (ts.map fun p=>p.1*(coefficientCount p.2 pre ss:ℤ)).sum

theorem multiplierDen_pos {α : Type} (ts : List (CoefficientTerm α)) : 0<multiplierDen ts := by
  induction ts with
  | nil=>simp [multiplierDen]
  | cons t ts ih=>exact Nat.mul_pos t.multiplier.den_pos ih

private theorem numerator_scale {α : Type} (ts : List (ℤ×CoefficientTerm α)) (z : ℤ)
    (pre : List α) (ss : List (List α)) :
    numeratorSum (ts.map fun p=>(p.1*z,p.2)) pre ss=z*numeratorSum ts pre ss := by
  induction ts with
  | nil=>simp [numeratorSum]
  | cons p ps ih=>
    change p.1*z*(coefficientCount p.2 pre ss:ℤ)+numeratorSum (ps.map fun p=>(p.1*z,p.2)) pre ss =
      z*(p.1*(coefficientCount p.2 pre ss:ℤ)+numeratorSum ps pre ss)
    rw [ih]
    ring

theorem clearedScore_value {α : Type} (ts : List (CoefficientTerm α)) (pre : List α)
    (ss : List (List α)) (hs : AllNonempty ss) :
    (numeratorSum (clearedTerms ts) pre ss:ℚ)=
      evalScore ts pre ss*(multiplierDen ts:ℚ)*(sampleSize ss:ℚ) := by
  have hs' : (sampleSize ss:ℚ)≠0:=by exact_mod_cast (sampleSize_pos hs).ne'
  induction ts with
  | nil=>simp [clearedTerms,numeratorSum,evalScore]
  | cons t ts ih=>
    change ((t.multiplier.num*(multiplierDen ts:ℤ)*(coefficientCount t pre ss:ℤ)+
       numeratorSum ((clearedTerms ts).map fun p=>(p.1*t.multiplier.den,p.2)) pre ss:ℤ):ℚ)=_
    rw [numerator_scale]
    push_cast
    rw [ih]
    simp only [evalScore,List.map_cons,List.sum_cons,multiplierDen,List.prod_cons,Nat.cast_mul]
    change _ = (t.multiplier*evalCoefficient t.factors t.caps t.query pre ss+evalScore ts pre ss)*
      ((t.multiplier.den:ℚ)*(multiplierDen ts:ℚ))*(sampleSize ss:ℚ)
    have ht : (t.multiplier.den:ℚ)≠0:=by exact_mod_cast t.multiplier.den_nz
    have hnum : (t.multiplier.num:ℚ)=t.multiplier*(t.multiplier.den:ℚ) := by
      calc
        _ = ((t.multiplier.num:ℚ)/(t.multiplier.den:ℚ))*(t.multiplier.den:ℚ) := (div_mul_cancel₀ _ ht).symm
        _ = _ := by rw [Rat.num_div_den]
    rw [coefficientCount_value,hnum]
    field_simp
    unfold multiplierDen evalScore
    ring

def scoreParts {α : Type} (ts : List (ℤ×CoefficientTerm α)) (pre : List α)
    (ss : List (List α)) : ℕ×ℕ :=
  ((ts.map fun p=>if 0≤p.1 then p.1.natAbs*coefficientCount p.2 pre ss else 0).sum,
   (ts.map fun p=>if 0≤p.1 then 0 else p.1.natAbs*coefficientCount p.2 pre ss).sum)

theorem scoreParts_exact {α : Type} (ts : List (ℤ×CoefficientTerm α)) (pre : List α)
    (ss : List (List α)) :
    ((scoreParts ts pre ss).1:ℤ)-((scoreParts ts pre ss).2:ℤ)=numeratorSum ts pre ss := by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>
    change (((if 0≤t.1 then t.1.natAbs*coefficientCount t.2 pre ss else 0)+
        (scoreParts ts pre ss).1 : ℕ):ℤ)-
        ((((if 0≤t.1 then 0 else t.1.natAbs*coefficientCount t.2 pre ss)+
        (scoreParts ts pre ss).2 : ℕ)):ℤ) =
        t.1*(coefficientCount t.2 pre ss:ℤ)+numeratorSum ts pre ss
    by_cases ht : 0≤t.1
    · rw [ite_eq_left ht,ite_eq_left ht,zero_add]
      push_cast
      rw [abs_of_nonneg ht]
      linarith [ih]
    · rw [ite_eq_right ht,ite_eq_right ht,zero_add]
      push_cast
      rw [abs_of_neg (lt_of_not_ge ht)]
      linarith [ih]

theorem score_compare_parts {α : Type} (ts : List (CoefficientTerm α))
    (p q : List α) (ss : List (List α)) (hs : AllNonempty ss) :
    let x:=scoreParts (clearedTerms ts) p ss
    let y:=scoreParts (clearedTerms ts) q ss
    evalScore ts p ss≤evalScore ts q ss ↔ x.1+y.2≤y.1+x.2 := by
  intro x y
  have hd : 0<(multiplierDen ts:ℚ):=by exact_mod_cast multiplierDen_pos ts
  have hS : 0<(sampleSize ss:ℚ):=by exact_mod_cast sampleSize_pos hs
  have hp:=clearedScore_value ts p ss hs
  have hq:=clearedScore_value ts q ss hs
  have H₁ : ((x.1:ℤ)-(x.2:ℤ))=numeratorSum (clearedTerms ts) p ss := scoreParts_exact _ _ _
  have H₂ : ((y.1:ℤ)-(y.2:ℤ))=numeratorSum (clearedTerms ts) q ss := scoreParts_exact _ _ _
  have he : evalScore ts p ss≤evalScore ts q ss ↔
    (numeratorSum (clearedTerms ts) p ss:ℚ)≤(numeratorSum (clearedTerms ts) q ss:ℚ) := by
    rw [hp,hq]
    constructor
    · intro h
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hd.le) hS.le
    · intro h
      exact le_of_mul_le_mul_right (le_of_mul_le_mul_right h hS) hd
  rw [he,←H₁,←H₂]
  constructor
  · intro h
    have h' : (x.1:ℤ)-(x.2:ℤ)≤(y.1:ℤ)-(y.2:ℤ) := by exact_mod_cast h
    omega
  · intro h
    have h' : (x.1:ℤ)-(x.2:ℤ)≤(y.1:ℤ)-(y.2:ℤ) := by omega
    exact_mod_cast h'

end SharpSparseBases.Algorithm
