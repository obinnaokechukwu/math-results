module
public import SharpSparseBases.AlgorithmTwoWeightedExpansion

/-! # Exact conditional coefficient expectations for completed column
multiplicities. No enumeration of future words is used by the DP. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators

def pairColumnFactor (F G : Factor) : Factor :=
  F.flatMap fun m=>G.map fun n=>(m.1++n.1,m.2*n.2)

theorem pairMultiplicityFactor_weighted (l f : ℕ) (x y : ColumnKind) :
    pairMultiplicityFactor l f x y = weightedMultiplicityFactor l
      (fun i=>pairColumnFactor (multiplicityW x (f+i)) (multiplicityW y (f+i))) := by
  unfold pairMultiplicityFactor weightedMultiplicityFactor pairColumnFactor
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i _
  rw [List.map_flatMap]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro m _
  rw [List.map_map]
  apply List.map_congr_left
  intro n _
  simp [Nat.mul_assoc]

private theorem sum_map_flatten {A B : Type*} (xs : List A) (f : A→List B) (g : B→ℕ) :
    ((xs.flatMap f).map g).sum=(xs.map fun x=>((f x).map g).sum).sum := by
  induction xs with
  | nil=>rfl
  | cons a as ih=>simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

private theorem sum_map_mul {A : Type*} (xs : List A) (w : ℕ) (f : A→ℕ) :
    (xs.map fun x=>w*f x).sum=w*(xs.map f).sum := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp [ih,Nat.mul_add]

private theorem sum_map_mul_right {A : Type*} (xs : List A) (w : ℕ) (f : A→ℕ) :
    (xs.map fun x=>f x*w).sum=(xs.map f).sum*w := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp [ih,Nat.add_mul]

/-- Two completed local factors test the same column multiplicity;
for fixed multiplicities the two coefficient variables separate. -/
theorem paired_completed_coeff {N : ℕ} (n : Fin N→ℕ) (x y : Fin N→ColumnKind) (k v : ℕ) :
    expansionCoeff (List.ofFn fun j=>pairColumnFactor (multiplicityW (x j) (n j)) (multiplicityW (y j) (n j))) [k,v]=
      expansionCoeff (List.ofFn fun j=>multiplicityW (x j) (n j)) [k]*
      expansionCoeff (List.ofFn fun j=>multiplicityW (y j) (n j)) [v] := by
  induction N generalizing k v with
  | zero=>
    by_cases hk : k=0 <;> by_cases hv : v=0 <;> simp [hk,hv,expansionCoeff]
  | succ N ih=>
    simp only [List.ofFn_succ]
    rw [expansionCoeff,pairColumnFactor,sum_map_flatten]
    rw [expansionCoeff,expansionCoeff]
    -- expand the product of two local sums into the true ordered local pair sum
    rw [←sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro m hm
    rw [List.map_map,Function.comp_def,←sum_map_mul]
    congr 1
    apply List.map_congr_left
    intro p hp
    have hm' : ∃ i,m.1=[i] := by cases x 0 <;> simp [multiplicityW] at hm <;> aesop
    have hp' : ∃ j,p.1=[j] := by cases y 0 <;> simp [multiplicityW] at hp <;> aesop
    obtain ⟨i,hi⟩:=hm'; obtain ⟨j,hj⟩:=hp'
    by_cases hik : i≤k <;> by_cases hjv : j≤v <;> simp [hi,hj,subtractDegree,hik,hjv]
    rw [ih (fun j=>n j.succ) (fun j=>x j.succ) (fun j=>y j.succ)]
    ring

/-- Actual conditional first moment of the completed multiplicity
polynomial from the source DP, with fixed prefix counts f. -/
theorem firstMultiplicityDP_expectation {l k N : ℕ} (hN : 0<N)
    (f : Fin N→ℕ) (x : Fin N→ColumnKind) :
    firstMultiplicityDP l k N f x =
      (∑ w : Fin l→Fin N,(expansionCoeff
        (List.ofFn fun j=>multiplicityW (x j) (f j+occurrenceCount w j)) [k-1]:ℚ))/(N:ℚ)^l := by
  rw [firstMultiplicityDP_coeff]
  have h := weightedMultiplicity_expansion l l (fun j i=>multiplicityW (x j) (f j+i)) [k-1]
  change expansionCoeff (List.ofFn fun j=>firstMultiplicityFactor l (f j) (x j)) [l,k-1] = _ at h
  rw [h]
  symm
  have hm := multiplicity_expectation (l:=l) (N:=N) hN (fun i=>expansionCoeff (List.ofFn fun j=>multiplicityW (x j) (f j+(i j).val)) [k-1])
  simpa [occurrenceVector, Nat.cast_mul, Nat.cast_sum, Nat.cast_prod, Nat.cast_ite] using hm

/-- Actual conditional paired expectation with shared future sample,
not two independent future samples. -/
theorem pairMultiplicityDP_expectation {l k N : ℕ} (hN : 0<N)
    (f : Fin N→ℕ) (x y : Fin N→ColumnKind) :
    pairMultiplicityDP l k N f x y =
      (∑ w : Fin l→Fin N,((expansionCoeff
        (List.ofFn fun j=>multiplicityW (x j) (f j+occurrenceCount w j)) [k-1]:ℚ)*
        (expansionCoeff (List.ofFn fun j=>multiplicityW (y j) (f j+occurrenceCount w j)) [k-1]:ℚ)))/(N:ℚ)^l := by
  rw [pairMultiplicityDP_coeff]
  simp_rw [pairMultiplicityFactor_weighted]
  rw [weightedMultiplicity_expansion]
  simp_rw [paired_completed_coeff]
  symm
  have h := multiplicity_expectation (l:=l) (N:=N) hN
    (fun i=>expansionCoeff (List.ofFn fun j=>multiplicityW (x j) (f j+(i j).val)) [k-1]*
      expansionCoeff (List.ofFn fun j=>multiplicityW (y j) (f j+(i j).val)) [k-1])
  simpa [occurrenceVector, Nat.cast_mul] using h

end SharpSparseBases.Algorithm
