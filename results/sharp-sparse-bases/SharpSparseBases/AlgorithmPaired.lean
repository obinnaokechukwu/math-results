module
public import SharpSparseBases.AlgorithmMarked

/-! # Two simultaneous marked rows on the same column
The local product is formed on each actual column before averaging.
At a common distinguished position its term contains all four variables. -/

@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.Algorithm

def pairMonomial (x y : Monomial) : Monomial :=
  (x.1 ++ y.1,x.2*y.2)

theorem subtractDegree_append {q a : Degree} (h : q.length=a.length) (q' a' : Degree) :
    subtractDegree (q++q') (a++a') =
      (subtractDegree q a).bind fun z =>
        (subtractDegree q' a').map (z ++ ·) := by
  induction q generalizing a with
  | nil =>
    have ha : a=[] := List.length_eq_zero_iff.mp h.symm
    subst a
    cases hd : subtractDegree q' a' <;> simp [subtractDegree,hd]
  | cons u us ih =>
    cases a with
    | nil => simp at h
    | cons v vs =>
      have hlen : us.length=vs.length := by simpa using h
      simp only [List.cons_append,subtractDegree]
      by_cases hv : v≤u
      · rw [ite_eq_left hv,ite_eq_left hv,ih hlen]
        cases h1 : subtractDegree us vs <;> cases h2 : subtractDegree q' a' <;> rfl
      · rw [ite_eq_right hv,ite_eq_right hv]
        rfl

theorem choiceCoeff_pair {l : List (Monomial × Monomial)} {q q' : Degree}
    (h : ∀ p∈l,p.1.1.length=q.length ∧ p.2.1.length=q'.length) :
    choiceCoeff (l.map fun p => pairMonomial p.1 p.2) (q++q') =
      choiceCoeff (l.map Prod.fst) q * choiceCoeff (l.map Prod.snd) q' := by
  induction l generalizing q q' with
  | nil =>
    simp only [List.map_nil,choiceCoeff,zeroCoeff,List.all_append,Bool.and_eq_true]
    cases hq : q.all (· == 0) <;> cases hq' : q'.all (· == 0) <;> simp
  | cons p l ih =>
    obtain ⟨⟨a,c⟩,⟨a',c'⟩⟩ := p
    have ha := h ((a,c),(a',c')) (by simp)
    simp only [List.map_cons,pairMonomial,choiceCoeff]
    rw [subtractDegree_append ha.1.symm]
    cases hs : subtractDegree q a with
    | none => simp
    | some z =>
      cases hs' : subtractDegree q' a' with
      | none => simp
      | some z' =>
        change c*c' * choiceCoeff (List.map (fun p => pairMonomial p.1 p.2) l) (z++z') =
          (c*choiceCoeff (List.map Prod.fst l) z) * (c'*choiceCoeff (List.map Prod.snd l) z')
        rw [ih (fun p hp => by
          have ht := h p (List.mem_cons_of_mem _ hp)
          exact ⟨ht.1.trans (subtractDegree_length hs).symm,ht.2.trans (subtractDegree_length hs').symm⟩)]
        ring

/-- Numerically ordered choices for one row, used on both sides. -/
def pairFactor {m n : ℕ} (x : Fin m → Monomial) (y : Fin n → Monomial) : Factor :=
  List.ofFn fun a : Fin (m*n) =>
    pairMonomial (x (finProdFinEquiv.symm a).1) (y (finProdFinEquiv.symm a).2)

def splitChoices (b m n : ℕ) : (Fin b→Fin (m*n)) ≃
    (Fin b→Fin m) × (Fin b→Fin n) where
  toFun f := (fun i => (finProdFinEquiv.symm (f i)).1,fun i => (finProdFinEquiv.symm (f i)).2)
  invFun p := fun i => finProdFinEquiv (p.1 i,p.2 i)
  left_inv f := by
    funext i
    change finProdFinEquiv (finProdFinEquiv.symm (f i))=f i
    exact Equiv.apply_symm_apply _ _
  right_inv p := by obtain ⟨x,y⟩ := p; simp

/-- For a fixed completed word, the paired local coefficient is the
product of the two marked counts. This factorization is deliberately
not performed before averaging an unfixed column. -/
theorem paired_coeff_product {b m n : ℕ} (x : Fin b → Fin m → Monomial)
    (y : Fin b → Fin n → Monomial) (q q' : Degree)
    (hx : ∀ i a,(x i a).1.length=q.length)
    (hy : ∀ i a,(y i a).1.length=q'.length) :
    expansionCoeff (List.ofFn fun i => pairFactor (x i) (y i)) (q++q') =
      expansionCoeff (List.ofFn fun i => List.ofFn (x i)) q *
      expansionCoeff (List.ofFn fun i => List.ofFn (y i)) q' := by
  classical
  unfold pairFactor
  rw [expansionCoeff_choices,expansionCoeff_choices,expansionCoeff_choices,Finset.sum_mul_sum]
  rw [←Finset.sum_product Finset.univ Finset.univ
    (fun p : (Fin b→Fin m) × (Fin b→Fin n) =>
      choiceCoeff (List.ofFn fun i => x i (p.1 i)) q *
      choiceCoeff (List.ofFn fun i => y i (p.2 i)) q'),Finset.univ_product_univ]
  apply Fintype.sum_equiv (splitChoices b m n)
  intro s
  let l := List.ofFn fun i => (x i ((finProdFinEquiv.symm (s i)).1),
    y i ((finProdFinEquiv.symm (s i)).2))
  have hlen : ∀ p∈l,p.1.1.length=q.length ∧ p.2.1.length=q'.length := by
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨hx _ _,hy _ _⟩
  have hh := choiceCoeff_pair hlen
  change choiceCoeff (List.ofFn fun i => pairMonomial
    (x i (finProdFinEquiv.symm (s i)).1) (y i (finProdFinEquiv.symm (s i)).2)) (q++q') =
      choiceCoeff (List.ofFn fun i => x i (finProdFinEquiv.symm (s i)).1) q *
      choiceCoeff (List.ofFn fun i => y i (finProdFinEquiv.symm (s i)).2) q'
  simpa only [l,List.map_ofFn,Function.comp_def] using hh

def markedMono (hit marked : Bool) (a : Fin 3) : Monomial :=
  ([(markedTerm hit marked a).1,(markedTerm hit marked a).2.1],
    (markedTerm hit marked a).2.2)

def pairedMarkedFactor (hx mx hy my : Bool) : Factor :=
  pairFactor (markedMono hx mx) (markedMono hy my)

/-- The same-position distinguished term is literally present with product
weight, not omitted by an independence approximation. -/
theorem pairedMarkedFactor_doubleMark (hx mx hy my : Bool) :
    pairedMarkedFactor hx mx hy my =
      List.ofFn (fun a : Fin 9 =>
        pairMonomial (markedMono hx mx ((finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).symm a).1)
          (markedMono hy my ((finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).symm a).2)) := rfl

/-- Exact product of the paper's two row witness counts (u,v mark
variables arranged adjacent to their own row variable). -/
theorem pairedMarked_Zrow {N b : ℕ} (k : ℕ)
    (I Ic J Jc : Finset (Fin N)) (Y : WeightedMarked.Sample N b) :
    ((expansionCoeff (List.ofFn fun j => pairedMarkedFactor
        (decide (Y j∈I)) (decide (Y j∈Ic)) (decide (Y j∈J)) (decide (Y j∈Jc)))
          [k,1,k,1] : ℕ) : ℝ) =
      WeightedMarked.Zrow k I Ic Y * WeightedMarked.Zrow k J Jc Y := by
  rw [show [k,1,k,1] = [k,1]++[k,1] from rfl]
  unfold pairedMarkedFactor
  have h := paired_coeff_product
    (fun j : Fin b => markedMono (decide (Y j∈I)) (decide (Y j∈Ic)))
    (fun j : Fin b => markedMono (decide (Y j∈J)) (decide (Y j∈Jc))) [k,1] [k,1]
    (fun _ _ => rfl) (fun _ _ => rfl)
  rw [h,Nat.cast_mul]
  exact congrArg₂ (· * ·) (markedCoefficient_Zrow k I Ic Y) (markedCoefficient_Zrow k J Jc Y)

end SharpSparseBases.Algorithm
