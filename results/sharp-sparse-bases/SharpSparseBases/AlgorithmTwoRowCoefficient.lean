module
public import SharpSparseBases.AlgorithmTwoWeightedExpansion
import all SharpSparseBases.UnweightedWitness
import Mathlib.Tactic

/-! # Actual completed row count equals its local multiplicity polynomial.
Every selected other column corresponds to one distinct current target,
and the unique distinguished column is mandatory. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators

def paddedMultiplicityTerm (c : ColumnKind) (n : ℕ) (j : Fin 2) : Monomial :=
  if j=0 then ([0],if c=.target then n else 1) else ([1],if c=.other then n else 0)

theorem paddedMultiplicity_convolve (c : ColumnKind) (n : ℕ) (q : Degree) (g : Degree→ℕ) :
    convolve (List.ofFn (paddedMultiplicityTerm c n)) q g=convolve (multiplicityW c n) q g := by
  cases c <;> simp [paddedMultiplicityTerm,List.ofFn_succ,convolve,multiplicityW]
  all_goals cases subtractDegree q [1] <;> simp

theorem paddedMultiplicity_expansion {N : ℕ} (c : Fin N→ColumnKind) (n : Fin N→ℕ) (q : Degree) :
    expansionCoeff (List.ofFn fun j=>List.ofFn (paddedMultiplicityTerm (c j) (n j))) q =
      expansionCoeff (List.ofFn fun j=>multiplicityW (c j) (n j)) q := by
  induction N generalizing q with
  | zero=>simp
  | succ N ih=>
    rw [List.ofFn_succ (f:=fun j=>List.ofFn (paddedMultiplicityTerm (c j) (n j))), List.ofFn_succ (f:=fun j=>multiplicityW (c j) (n j)), expansionCoeff_cons, expansionCoeff_cons]
    change convolve (List.ofFn (paddedMultiplicityTerm (c 0) (n 0))) q (expansionCoeff (List.ofFn fun j : Fin N=>List.ofFn (paddedMultiplicityTerm (c j.succ) (n j.succ)))) = convolve (multiplicityW (c 0) (n 0)) q (expansionCoeff (List.ofFn fun j : Fin N=>multiplicityW (c j.succ) (n j.succ)))
    rw [paddedMultiplicity_convolve]
    exact convolve_congr _ _ fun z=>ih _ _ z

private theorem choiceCoeff_one (terms : List (ℕ×ℕ)) (k : ℕ) :
    choiceCoeff (terms.map fun t=>([t.1],t.2)) [k]=
      if (terms.map Prod.fst).sum=k then (terms.map Prod.snd).prod else 0 := by
  induction terms generalizing k with
  | nil=>by_cases hk : k=0 <;> simp [choiceCoeff,zeroCoeff,hk,Ne.symm]
  | cons p ps ih=>
    obtain ⟨i,w⟩:=p
    simp only [List.map_cons,choiceCoeff,subtractDegree,Option.map_some,List.sum_cons,List.prod_cons]
    by_cases hi : i≤k
    · rw [ite_eq_left hi]
      dsimp only
      rw [ih]
      have he : (ps.map Prod.fst).sum=k-i ↔ i+(ps.map Prod.fst).sum=k := by omega
      by_cases h : i+(ps.map Prod.fst).sum=k
      · rw [ite_eq_left h,ite_eq_left (he.mpr h)]
      · simp [h,mt he.mp h]
    · rw [ite_eq_right hi]
      have hn : ¬i+(ps.map Prod.fst).sum=k := by omega
      simp [hn]

def binaryChoiceSet {N : ℕ} (s : Fin N→Fin 2) : Finset (Fin N) :=
  Finset.univ.filter fun j=>s j≠0

def binaryChoiceState {N : ℕ} (S : Finset (Fin N)) : Fin N→Fin 2 :=
  fun j=>if j∈S then 1 else 0

def binaryChoiceEquiv (N : ℕ) : (Fin N→Fin 2) ≃ Finset (Fin N) where
  toFun := binaryChoiceSet
  invFun := binaryChoiceState
  left_inv s := by
    funext j
    by_cases h : s j=0
    · simp [binaryChoiceSet,binaryChoiceState,h]
    · have h1 : s j=1 := by omega
      simp [binaryChoiceSet,binaryChoiceState,h1]
  right_inv S := by ext j; by_cases h : j∈S <;> simp [binaryChoiceSet,binaryChoiceState,h]

theorem completedMultiplicity_subset_coeff {N : ℕ} (c : Fin N→ColumnKind) (n : Fin N→ℕ) (k : ℕ) :
    expansionCoeff (List.ofFn fun j=>multiplicityW (c j) (n j)) [k]=
      ∑ D : Finset (Fin N),if D.card=k then
        ∏ j,if j∈D then (if c j=.other then n j else 0) else (if c j=.target then n j else 1)
      else 0 := by
  classical
  rw [←paddedMultiplicity_expansion,expansionCoeff_choices]
  apply Fintype.sum_equiv (binaryChoiceEquiv N)
  intro s
  let terms (j : Fin N) : ℕ×ℕ :=
    (if s j=0 then 0 else 1,if s j=0 then (if c j=.target then n j else 1) else (if c j=.other then n j else 0))
  have he : (List.ofFn fun j=>paddedMultiplicityTerm (c j) (n j) (s j)) =
      (List.ofFn terms).map fun t=>([t.1],t.2) := by
    rw [List.map_ofFn]
    congr 1
    funext j
    by_cases h : s j=0 <;> simp [paddedMultiplicityTerm,terms,h]
  rw [he,choiceCoeff_one]
  simp only [List.map_ofFn,Function.comp_def,List.sum_ofFn,List.prod_ofFn]
  have hcard : (∑ j : Fin N, (if s j=0 then 0 else 1 : ℕ)) = (binaryChoiceSet s).card := by
    rw [binaryChoiceSet,Finset.card_eq_sum_ones,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : s j=0 <;> simp [h]
  have hterm (j : Fin N) : (terms j).1=if s j=0 then 0 else 1 := rfl
  simp_rw [hterm]
  rw [hcard]
  change _ = if (binaryChoiceSet s).card = k then _ else 0
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  change (terms j).2 = if j ∈ binaryChoiceSet s then _ else _
  by_cases h : s j=0 <;> simp [terms,binaryChoiceSet,h]

/-- Actual column kind for fixed row and distinguished current target. -/
noncomputable def solvedColumnKind {X A : Type} [Fintype A] [DecidableEq A]
    {Z : Fin 0→Type} {N : ℕ} (T : SolvedTable X A Z (Fin N)) (x : X) (a : A) (y : Fin N) : ColumnKind := by
  classical
  exact if y=T.F x a emptyMiddle then .target else if ∃ c : A,T.F x c emptyMiddle=y then .other else .unused

theorem solvedColumnKind_target {X A : Type} [Fintype A] [DecidableEq A]
    {Z : Fin 0→Type} {N : ℕ} (T : SolvedTable X A Z (Fin N)) (x : X) (a : A) (y : Fin N) :
    solvedColumnKind T x a y=.target ↔ y=T.F x a emptyMiddle := by
  classical
  unfold solvedColumnKind
  split
  · simp_all
  · split <;> simp_all

theorem solvedColumnKind_other {X A : Type} [Fintype A] [DecidableEq A]
    {Z : Fin 0→Type} {N : ℕ} (T : SolvedTable X A Z (Fin N)) (x : X) (a : A) (y : Fin N) :
    solvedColumnKind T x a y=.other ↔ ∃ c : A,c≠a ∧ T.F x c emptyMiddle=y := by
  classical
  unfold solvedColumnKind
  by_cases hy : y=T.F x a emptyMiddle
  · rw [ite_eq_left hy]
    simp
    intro c hne he
    exact hne (T.injective_target x emptyMiddle (he.trans hy))
  · rw [ite_eq_right hy]
    split
    · rename_i he
      simp
      obtain ⟨c,hc⟩:=he
      exact ⟨c,fun h=>hy (h ▸ hc.symm),hc⟩
    · simp_all


/-- Remove the zero-weight states; the mandatory target column contributes
its multiplicity once and every chosen ordinary column contributes once. -/
theorem completedSolved_coeff_subsets {X A : Type} [Fintype A] [DecidableEq A]
    {Z : Fin 0→Type} {N : ℕ} (T : SolvedTable X A Z (Fin N)) (x : X) (a : A)
    (n : Fin N→ℕ) (k : ℕ) :
    expansionCoeff (List.ofFn fun j=>multiplicityW (solvedColumnKind T x a j) (n j)) [k] =
      ∑ D : Finset (Fin N),if D.card=k ∧ (∀ j∈D,solvedColumnKind T x a j=.other) then
        n (T.F x a emptyMiddle)*∏ j∈D,n j else 0 := by
  classical
  rw [completedMultiplicity_subset_coeff]
  apply Finset.sum_congr rfl
  intro D _
  by_cases hcard : D.card=k
  · rw [ite_eq_left hcard]
    by_cases hD : ∀ j∈D,solvedColumnKind T x a j=.other
    · rw [ite_eq_left ⟨hcard,hD⟩]
      let distinguished := T.F x a emptyMiddle
      have hnot : distinguished∉D := by
        intro hd
        have ht := (solvedColumnKind_target T x a distinguished).mpr rfl
        have ho := hD distinguished hd
        rw [ht] at ho
        contradiction
      have hmul (j : Fin N) :
          (if j∈D then (if solvedColumnKind T x a j=.other then n j else 0)
            else if solvedColumnKind T x a j=.target then n j else 1)=
          (if j=distinguished then n j else 1)*(if j∈D then n j else 1) := by
        by_cases hj : j∈D
        · have ht : j≠distinguished := fun he=>hnot (he ▸ hj)
          simp [hj,hD j hj,ht]
        · simp [hj,solvedColumnKind_target,distinguished]
      simp_rw [hmul,Finset.prod_mul_distrib]
      have htarget : (∏ j : Fin N,if j=distinguished then n j else 1)=n distinguished := by simp
      have hother : (∏ j : Fin N,if j∈D then n j else 1)=∏ j∈D,n j := by
        rw [←Finset.prod_filter]
        simp
      rw [htarget,hother]
    · rw [ite_eq_right (fun h=>hD h.2)]
      push Not at hD
      obtain ⟨j,hj,hkind⟩:=hD
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [hj,hkind]
  · simp [hcard]

/-- Actual marked witness count over target subsets equals the literal
completed local column coefficient. Distinct symbols give distinct columns. -/
theorem rowMarkedCount_completedCoeff {X A : Type} [Fintype A] [DecidableEq A]
    {Z : Fin 0→Type} {N b k : ℕ} (hk : 0<k) (T : SolvedTable X A Z (Fin N))
    (x : X) (a : A) (sample : UnweightedSample Z (Fin N) b) :
    rowMarkedCount (k:=k) T x a sample =
      (expansionCoeff (List.ofFn fun j=>multiplicityW (solvedColumnKind T x a j)
        (occurrenceCount sample.2 j)) [k-1]:ℝ) := by
  classical
  rw [rowMarkedCount_multiplicities,completedSolved_coeff_subsets]
  push_cast
  let c (z : A) := T.F x z emptyMiddle
  have hc : Function.Injective c := T.injective_target x emptyMiddle
  let n (j : Fin N) := occurrenceCount sample.2 j
  let E : Finset (Finset A) := Finset.univ.filter fun S=>S.card=k ∧ a∈S
  let D : Finset (Finset (Fin N)) := Finset.univ.filter fun U=>U.card=k-1 ∧
    ∀ j∈U,solvedColumnKind T x a j=.other
  have hsum : (∑ S : {S : Finset A // S.card=k ∧ a∈S},
      ∏ v : {v // v∈S.val},(n (c v.val):ℝ))=∑ S∈E,∏ v∈S,(n (c v):ℝ) := by
    rw [Finset.sum_subtype (p:=fun S : Finset A=>S.card=k ∧ a∈S) E (by simp [E]) (fun S=>∏ v∈S,(n (c v):ℝ))]
    apply Finset.sum_congr rfl
    intro S _
    change ∏ v∈S.val.attach,(n (c v.val):ℝ) = ∏ v∈S.val,(n (c v):ℝ)
    exact Finset.prod_attach S.val (fun v : A=>(n (c v):ℝ))
  rw [hsum]
  change _=∑ U : Finset (Fin N),if U.card=k-1 ∧ (∀ j∈U,solvedColumnKind T x a j=.other) then
    (n (c a):ℝ)*∏ j∈U,(n j:ℝ) else 0
  rw [←Finset.sum_filter]
  change _=∑ U∈D,(n (c a):ℝ)*∏ j∈U,(n j:ℝ)
  apply Finset.sum_bij (fun S _ => (S.erase a).image c)
  · intro S hS
    obtain ⟨hcard,ha⟩ := (Finset.mem_filter.mp hS).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_,?_⟩
    · rw [Finset.card_image_of_injective _ hc,Finset.card_erase_of_mem ha,hcard]
    · intro j hj
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
      exact (solvedColumnKind_other T x a _).mpr ⟨v,(Finset.mem_erase.mp hv).1,rfl⟩
  · intro S hS U hU he
    have haS := (Finset.mem_filter.mp hS).2.2
    have haU := (Finset.mem_filter.mp hU).2.2
    have herase : S.erase a=U.erase a := by
      ext v
      constructor
      · intro hv
        have h : c v∈(S.erase a).image c := Finset.mem_image.mpr ⟨v,hv,rfl⟩
        rw [he] at h
        obtain ⟨w,hw,hvw⟩ := Finset.mem_image.mp h
        exact hc hvw ▸ hw
      · intro hv
        have h : c v∈(U.erase a).image c := Finset.mem_image.mpr ⟨v,hv,rfl⟩
        rw [←he] at h
        obtain ⟨w,hw,hvw⟩ := Finset.mem_image.mp h
        exact hc hvw ▸ hw
    calc
      S=insert a (S.erase a):=(Finset.insert_erase haS).symm
      _=insert a (U.erase a):=congrArg (insert a) herase
      _=U:=Finset.insert_erase haU
  · intro U hU
    obtain ⟨hcard,hUkind⟩ := (Finset.mem_filter.mp hU).2
    let S := Finset.univ.filter fun v : A=>c v∈U
    have ha : a∉S := by
      intro h
      have hU := (Finset.mem_filter.mp h).2
      obtain ⟨v,hv,hEq⟩ := (solvedColumnKind_other T x a _).mp (hUkind _ hU)
      exact hv (hc hEq)
    have himage : S.image c=U := by
      ext j
      constructor
      · intro h
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
        exact (Finset.mem_filter.mp hv).2
      · intro hj
        obtain ⟨v,_,he⟩ := (solvedColumnKind_other T x a j).mp (hUkind j hj)
        exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change T.F x v emptyMiddle ∈ U; rw [he]; exact hj⟩,he⟩
    have hS : S.card=k-1 := by rw [←Finset.card_image_of_injective S hc,himage,hcard]
    refine ⟨insert a S,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,Finset.mem_insert_self _ _⟩,?_⟩
    · rw [Finset.card_insert_of_notMem ha,hS]; omega
    · rw [Finset.erase_insert_eq_erase,Finset.erase_eq_of_notMem ha,himage]
  · intro S hS
    have ha := (Finset.mem_filter.mp hS).2.2
    rw [Finset.prod_image (fun v _ w _ he=>hc he),←Finset.mul_prod_erase _ _ ha]

end SharpSparseBases.Algorithm
