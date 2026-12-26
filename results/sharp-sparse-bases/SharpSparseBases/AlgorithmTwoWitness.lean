module
public import SharpSparseBases.AlgorithmTwoFactor
public import SharpSparseBases.UnweightedWitness
import all SharpSparseBases.UnweightedWitness
import Mathlib.Tactic

/-! # Actual two-factor witness multiplicity.
With no intermediate axes, different target symbols determine
different last columns. A successful injection is exactly a choice
of one occurrence of each required column; injectivity is automatic. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
universe u
variable {X A Y : Type u} {Z : Fin 0→Type u} {b k : ℕ}

def emptyMiddle : Tuple Z := fun i => Fin.elim0 i

def occurrenceCount [DecidableEq Y] (sample : Fin b→Y) (y : Y) : ℕ :=
  (Finset.univ.filter fun j=>sample j=y).card

abbrev successfulChoices (T : SolvedTable X A Z Y) (x : X)
    (sample : UnweightedSample Z Y b) (S : Finset A) :=
  {f : Fin 1→({c // c∈S} ↪ Fin b) //
    ∀ c : {c // c∈S},sample.2 (f 0 c)=T.F x c.val emptyMiddle}

def choicesEquiv (T : SolvedTable X A Z Y) (x : X)
    (sample : UnweightedSample Z Y b) (S : Finset A) :
    successfulChoices T x sample S ≃
      (∀ c : {c // c∈S},{j : Fin b // sample.2 j=T.F x c.val emptyMiddle}) where
  toFun f c := ⟨f.val 0 c,f.property c⟩
  invFun p :=
    ⟨fun _=>⟨fun c=>(p c).val,by
      intro c d he
      apply Subtype.ext
      apply T.injective_target x emptyMiddle
      exact (p c).property.symm.trans ((congrArg sample.2 he).trans (p d).property)⟩,
      fun c=>(p c).property⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    ext c
    rfl
  right_inv p := by
    funext c
    apply Subtype.ext
    rfl

theorem witness_count_product [DecidableEq Y] (T : SolvedTable X A Z Y) (x : X)
    (sample : UnweightedSample Z Y b) (S : Finset A) :
    Fintype.card (successfulChoices T x sample S) =
      ∏ c : {c // c∈S},occurrenceCount sample.2 (T.F x c.val emptyMiddle) := by
  classical
  rw [Fintype.card_congr (choicesEquiv T x sample S),Fintype.card_pi]
  simp [occurrenceCount,Fintype.card_subtype]

theorem witnessSuccess_emptyMiddle [DecidableEq A] (T : SolvedTable X A Z Y) (x : X)
    (sample : UnweightedSample Z Y b) (a : A) (w : MarkedWitness A a 0 b k) :
    witnessSuccess T x (forgetMark w) sample ↔
      ∀ c : {c // c∈w.1.val},sample.2 (w.2 0 c)=T.F x c.val emptyMiddle := by
  unfold witnessSuccess
  have hm (c : {c // c∈w.1.val}) :
      (fun i=>sample.1 i ((forgetMark w).2 i.castSucc c))=emptyMiddle := by
    funext i
    exact Fin.elim0 i
  constructor
  · intro h c
    have he:=h c
    rw [hm c] at he
    exact he
  · intro h c
    rw [hm c]
    exact h c

theorem rowMarkedCount_multiplicities [Fintype A] [DecidableEq A] [DecidableEq Y]
    (T : SolvedTable X A Z Y) (x : X) (a : A) (sample : UnweightedSample Z Y b) :
    rowMarkedCount (k:=k) T x a sample =
      ∑ S : {S : Finset A // S.card=k ∧ a∈S},
        ∏ c : {c // c∈S.val},(occurrenceCount sample.2 (T.F x c.val emptyMiddle):ℝ) := by
  classical
  unfold rowMarkedCount MarkedWitness
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro S _
  have he (f : Fin 1→({c // c∈S.val} ↪ Fin b)) :
      witnessSuccess T x (forgetMark (⟨S,f⟩ : MarkedWitness A a 0 b k)) sample ↔
      ∀ c : {c // c∈S.val},sample.2 (f 0 c)=T.F x c.val emptyMiddle :=
    witnessSuccess_emptyMiddle T x sample a ⟨S,f⟩
  simp_rw [he]
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have hcard : (Finset.univ.filter fun f : Fin 1→({c // c∈S.val} ↪ Fin b)=>
      ∀ c : {c // c∈S.val},sample.2 (f 0 c)=T.F x c.val emptyMiddle).card =
      Fintype.card (successfulChoices T x sample S.val) := by
    simp [successfulChoices,Fintype.card_subtype]
  rw [hcard,witness_count_product]
  push_cast
  rfl

end SharpSparseBases.Algorithm
