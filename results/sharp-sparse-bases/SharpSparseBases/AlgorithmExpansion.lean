module
public import SharpSparseBases.AlgorithmDP

/-! # Literal product coefficients and integer denominator clearing -/

@[expose] public section
namespace SharpSparseBases.Algorithm

/-- Addition on exponent vectors of equal arity. -/
def addDegree : Degree → Degree → Option Degree
  | [], [] => some []
  | a :: as, b :: bs => (addDegree as bs).map ((a+b) :: ·)
  | _, _ => none

theorem subtractDegree_iff_addDegree (q a z : Degree) :
    subtractDegree q a = some z ↔ addDegree a z = some q := by
  induction q generalizing a z with
  | nil => cases a <;> cases z <;> simp [subtractDegree,addDegree,Option.map_eq_some_iff]
  | cons q qs ih =>
    cases a with
    | nil => cases z <;> simp [subtractDegree,addDegree]
    | cons a as =>
      cases z with
      | nil =>
        simp [subtractDegree,addDegree,Option.map_eq_some_iff]
      | cons z zs =>
        simp only [subtractDegree,addDegree]
        by_cases ha : a ≤ q
        · rw [ite_eq_left ha]
          simp only [Option.map_eq_some_iff,List.cons.injEq]
          constructor
          · rintro ⟨v,hv,hhead,rfl⟩
            exact ⟨qs,(ih as v).mp hv,by omega,rfl⟩
          · rintro ⟨v,hv,hhead,rfl⟩
            exact ⟨zs,(ih as zs).mpr hv,by omega,rfl⟩
        · rw [ite_eq_right ha]
          constructor
          · intro h; contradiction
          · intro hh
            obtain ⟨v,_,h⟩ := Option.map_eq_some_iff.mp hh
            have he := List.cons.inj h
            omega

/-- Every product term, with its multiplicity. This exponential expansion
is semantic only; coefficientDP never evaluates it. -/
def expandedTerms (d : ℕ) : List Factor → Factor
  | [] => [(List.replicate d 0,1)]
  | f :: fs => f.flatMap fun (a,c) =>
      (expandedTerms d fs).filterMap fun (z,v) =>
        (addDegree a z).map fun q => (q,c*v)

def termCoeff (q : Degree) (terms : Factor) : ℕ :=
  (terms.map fun (a,c) => if a = q then c else 0).sum

theorem subtractDegree_length {q a z : Degree} (h : subtractDegree q a = some z) :
    z.length = q.length := by
  induction q generalizing a z with
  | nil =>
    cases a <;> simp [subtractDegree] at h
    subst z
    rfl
  | cons q qs ih =>
    cases a with
    | nil => simp [subtractDegree] at h
    | cons a as =>
      simp only [subtractDegree] at h
      split at h
      · cases hs : subtractDegree qs as with
        | none => simp [hs] at h
        | some ts =>
          simp [hs] at h
          subst z
          simpa using ih hs
      · simp at h

private theorem termCoeff_cons (q a : Degree) (c : ℕ) (l : Factor) :
    termCoeff q ((a,c)::l) = (if a = q then c else 0) + termCoeff q l := rfl

private theorem sum_map_weight (l : Factor) (q a : Degree) (c : ℕ) :
    termCoeff q (l.filterMap fun (z,v) => (addDegree a z).map fun p => (p,c*v)) =
      match subtractDegree q a with
      | none => 0
      | some z => c * termCoeff z l := by
  induction l with
  | nil => cases h : subtractDegree q a <;> simp [termCoeff]
  | cons m rest ih =>
    obtain ⟨z,v⟩ := m
    have ht : addDegree a z = some q ↔ subtractDegree q a = some z :=
      (subtractDegree_iff_addDegree q a z).symm
    cases ha : addDegree a z with
    | none =>
      simp only [List.filterMap_cons,ha,Option.map_none]
      rw [ih]
      cases hs : subtractDegree q a with
      | none => rfl
      | some u =>
        have hne : z ≠ u := by
          intro he
          subst u
          have hh := ht.mpr hs
          simp [ha] at hh
        change c * termCoeff u rest = c * termCoeff u ((z,v)::rest)
        rw [termCoeff_cons,ite_eq_right hne,Nat.zero_add]
    | some p =>
      simp only [List.filterMap_cons,ha,Option.map_some,termCoeff_cons]
      rw [ih]
      cases hs : subtractDegree q a with
      | none =>
        have hn : p ≠ q := fun h => by
          have hh := ht.mp (ha.trans (congrArg some h))
          rw [hs] at hh
          contradiction
        simp [hn]
      | some u =>
        have hh : p = q ↔ u = z := by simpa [ha,hs] using ht
        by_cases h : p = q
        · have hz := hh.mp h
          subst u
          simp [h,Nat.mul_add]
        · have hz : z ≠ u := fun he => h (hh.mpr he.symm)
          simp only [ite_eq_right h,ite_eq_right hz,Nat.zero_add]

theorem expansionCoeff_eq_expandedTerms (d : ℕ) (fs : List Factor) (q : Degree)
    (hq : q.length = d) :
    expansionCoeff fs q = termCoeff q (expandedTerms d fs) := by
  induction fs generalizing q with
  | nil =>
    simp only [expansionCoeff,expandedTerms,termCoeff,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero]
    have hzero : q.all (· == 0) = true ↔ List.replicate d 0 = q := by
      subst d
      induction q with
      | nil => simp
      | cons x xs ih =>
        simp only [List.length_cons,List.replicate_succ,List.all_cons,Bool.and_eq_true,beq_iff_eq,List.cons.injEq]
        exact ⟨fun ⟨hx,ht⟩ => ⟨hx.symm,ih.mp ht⟩,fun ⟨hx,ht⟩ => ⟨hx.symm,ih.mpr ht⟩⟩
    by_cases h : q.all (· == 0) = true
    · simp [h,hzero.mp h]
    · simp [h,mt hzero.mpr h]
  | cons f fs ih =>
    unfold expansionCoeff expandedTerms
    induction f with
    | nil => rfl
    | cons m f hf =>
      obtain ⟨a,c⟩ := m
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons]
      rw [show termCoeff q _ = termCoeff q ((expandedTerms d fs).filterMap
          (fun (z,v) => (addDegree a z).map fun p => (p,c*v))) + termCoeff q
          (f.flatMap fun (a,c) => (expandedTerms d fs).filterMap
            fun (z,v) => (addDegree a z).map fun p => (p,c*v)) from by simp [termCoeff,List.sum_append]]
      rw [sum_map_weight,←hf]
      cases hs : subtractDegree q a with
      | none => simp
      | some z =>
        change c * expansionCoeff fs z + _ = c * termCoeff z (expandedTerms d fs) + _
        rw [ih z ((subtractDegree_length hs).trans hq)]

theorem boundedDegree_length {caps q : Degree} (h : BoundedDegree caps q) :
    q.length = caps.length := by
  induction caps generalizing q with
  | nil => cases q <;> simp [BoundedDegree] at h ⊢
  | cons c cs ih =>
    cases q with
    | nil => simp [BoundedDegree] at h
    | cons q qs => simpa using ih h.2

/-- The executable truncated table returns a coefficient of the literal
finite-product expansion. -/
theorem coefficientDP_literal (caps : Degree) (fs : List Factor) (q : Degree)
    (hq : BoundedDegree caps q) :
    lookup (coefficientDP caps fs) q = termCoeff q (expandedTerms caps.length fs) :=
  (coefficientDP_correct caps fs q hq).trans
    (expansionCoeff_eq_expandedTerms caps.length fs q (boundedDegree_length hq))

end SharpSparseBases.Algorithm
