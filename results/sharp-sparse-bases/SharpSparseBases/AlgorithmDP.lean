module
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Range
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Nat.Basic

/-! # Executable dense truncated coefficient dynamic programming

The coefficient tables are lists of pairs, not an oracle for polynomial
coefficients. Linear lookup is deliberately sufficient: the dimension is
fixed and the number of exponent vectors is polynomial in the truncation
bounds. Coefficients are nonnegative integers after a common denominator
has been cleared. -/

@[expose] public section

namespace SharpSparseBases.Algorithm

abbrev Degree := List ℕ
abbrev Monomial := Degree × ℕ
abbrev Factor := List Monomial
abbrev CoeffTable := List (Degree × ℕ)

/-- A retained exponent is bounded componentwise by the truncation degrees. -/
def BoundedDegree : Degree → Degree → Prop
  | [], [] => True
  | cap :: cs, i :: is => i ≤ cap ∧ BoundedDegree cs is
  | _, _ => False

/-- Canonical cartesian enumeration of all retained exponent vectors. -/
def degrees : Degree → List Degree
  | [] => [[]]
  | c :: cs => (List.range (c+1)).flatMap (fun i => (degrees cs).map (i :: ·))

theorem mem_degrees (caps x : Degree) : x ∈ degrees caps ↔ BoundedDegree caps x := by
  induction caps generalizing x with
  | nil => cases x <;> simp [degrees,BoundedDegree]
  | cons c cs ih =>
    cases x with
    | nil => simp [degrees,BoundedDegree]
    | cons i is =>
      simp only [degrees,List.mem_flatMap,List.mem_range,List.mem_map,BoundedDegree]
      constructor
      · rintro ⟨j,hj,z,hz,hEq⟩
        cases hEq
        exact ⟨by omega,(ih _).mp hz⟩
      · rintro ⟨hi,his⟩
        exact ⟨i,by omega,is,(ih _).mpr his,rfl⟩

theorem degrees_length (caps : Degree) :
    (degrees caps).length = (caps.map (·+1)).prod := by
  induction caps with
  | nil => rfl
  | cons c cs ih =>
    simp [degrees,List.length_flatMap,ih,List.sum_replicate]

/-- Componentwise subtraction, rejecting a monomial if it exceeds the target
exponent in any coordinate, or if the arities differ. -/
def subtractDegree : Degree → Degree → Option Degree
  | [], [] => some []
  | q :: qs, a :: as =>
      if a ≤ q then (subtractDegree qs as).map ((q-a) :: ·) else none
  | _, _ => none

theorem subtractDegree_bounded {caps q a z : Degree}
    (hq : BoundedDegree caps q) (h : subtractDegree q a = some z) :
    BoundedDegree caps z := by
  induction caps generalizing q a z with
  | nil =>
    cases q with
    | nil =>
      cases a with
      | nil => simp [subtractDegree] at h; subst z; trivial
      | cons => simp [subtractDegree] at h
    | cons => simp [BoundedDegree] at hq
  | cons c cs ih =>
    cases q with
    | nil => simp [BoundedDegree] at hq
    | cons t ts =>
      cases a with
      | nil => simp [subtractDegree] at h
      | cons e es =>
        simp only [subtractDegree] at h
        split at h
        · cases hs : subtractDegree ts es with
          | none => simp [hs] at h
          | some v =>
            simp only [hs,Option.map_some,Option.some.injEq] at h
            subst z
            exact ⟨(Nat.sub_le _ _).trans hq.1,ih hq.2 hs⟩
        · simp at h

/-- Coefficient semantics by finite product expansion (not used by dp). -/
def expansionCoeff : List Factor → Degree → ℕ
  | [], q => if q.all (· == 0) then 1 else 0
  | f :: fs, q => (f.map fun (a,c) =>
      match subtractDegree q a with
      | none => 0
      | some z => c * expansionCoeff fs z).sum

/-- The physical association-list lookup, returning zero off the retained set. -/
def lookup : CoeffTable → Degree → ℕ
  | [], _ => 0
  | (x,c) :: rest, q => if x = q then c else lookup rest q

theorem lookup_mapped {xs : List Degree} (f : Degree → ℕ) {q : Degree}
    (h : q ∈ xs) : lookup (xs.map fun x => (x,f x)) q = f q := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.map_cons,lookup]
    split
    · rename_i he
      rw [he]
    · rename_i hne
      exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm hne))

def zeroCoeff (q : Degree) : ℕ := if q.all (· == 0) then 1 else 0

def baseTable (caps : Degree) : CoeffTable :=
  (degrees caps).map fun q => (q,zeroCoeff q)

/-- One actual full row update. Each lookup addresses the previous row. -/
def coeffStep (caps : Degree) (f : Factor) (prev : CoeffTable) : CoeffTable :=
  (degrees caps).map fun q =>
    (q,(f.map fun (a,c) =>
      match subtractDegree q a with
      | none => 0
      | some z => c * lookup prev z).sum)

/-- A single row per factor; multiplication never expands the product into
its exponentially many choices. -/
def coefficientDP (caps : Degree) : List Factor → CoeffTable
  | [] => baseTable caps
  | f :: fs => coeffStep caps f (coefficientDP caps fs)

theorem coefficientDP_length (caps : Degree) (fs : List Factor) :
    (coefficientDP caps fs).length = (degrees caps).length := by
  cases fs <;> simp [coefficientDP,baseTable,coeffStep]

theorem coefficientDP_correct (caps : Degree) (fs : List Factor) (q : Degree)
    (hq : BoundedDegree caps q) :
    lookup (coefficientDP caps fs) q = expansionCoeff fs q := by
  induction fs generalizing q with
  | nil =>
    unfold coefficientDP baseTable
    rw [lookup_mapped _ ((mem_degrees caps q).mpr hq)]
    rfl
  | cons f fs ih =>
    unfold coefficientDP coeffStep
    rw [lookup_mapped _ ((mem_degrees caps q).mpr hq)]
    unfold expansionCoeff
    congr 1
    apply List.map_congr_left
    intro ⟨a,c⟩ _
    cases hs : subtractDegree q a with
    | none => simp [hs]
    | some z => simp [hs,ih z (subtractDegree_bounded hq hs)]

/-- Total weight of a factor; its product bounds every coefficient. -/
def factorWeight (f : Factor) : ℕ := (f.map Prod.snd).sum

def totalWeight (fs : List Factor) : ℕ := (fs.map factorWeight).prod

theorem expansionCoeff_le_totalWeight (fs : List Factor) (q : Degree) :
    expansionCoeff fs q ≤ totalWeight fs := by
  induction fs generalizing q with
  | nil => simp [expansionCoeff,totalWeight]; split <;> omega
  | cons f fs ih =>
    change (f.map (fun (a,c) => match subtractDegree q a with
      | none => 0 | some z => c * expansionCoeff fs z)).sum ≤ factorWeight f * totalWeight fs
    induction f with
    | nil => simp [factorWeight]
    | cons m rest hrest =>
      obtain ⟨a,c⟩ := m
      have head : (match subtractDegree q a with
          | none => 0 | some z => c * expansionCoeff fs z) ≤ c * totalWeight fs := by
        cases h : subtractDegree q a with
        | none => exact Nat.zero_le _
        | some z => exact Nat.mul_le_mul_left _ (ih z)
      change _ + _ ≤ factorWeight ((a,c)::rest) * totalWeight fs
      rw [show factorWeight ((a,c)::rest) = c+factorWeight rest from rfl, Nat.add_mul]
      exact Nat.add_le_add head hrest


theorem coefficientDP_bounded (caps : Degree) (fs : List Factor) (q : Degree)
    (hq : BoundedDegree caps q) :
    lookup (coefficientDP caps fs) q ≤ totalWeight fs :=
  (coefficientDP_correct caps fs q hq).trans_le (expansionCoeff_le_totalWeight fs q)

end SharpSparseBases.Algorithm
