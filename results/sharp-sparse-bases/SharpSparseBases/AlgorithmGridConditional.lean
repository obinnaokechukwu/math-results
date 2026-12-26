module
public import SharpSparseBases.AlgorithmGridFix
import all SharpSparseBases.WitnessPrivateDraw
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
universe u v
variable {I : Type u} {α : I→Type v} [Fintype I] [DecidableEq I]
  [∀ i,DecidableEq (α i)]

def branchRest (F : ∀ i,Finset (α i)) (i : I) (a : {a // a∈F i}) :
    SupportAssignment (fixSupport F i a) ≃
      (∀ j : {j // j≠i},{z // z∈F j.val}) where
  toFun p j:=unfix F i a p j.val
  invFun r j:=
    if hj : j=i then ⟨hj.symm ▸ a.val,by simp [fixSupport,hj]⟩
    else ⟨(r ⟨j,hj⟩).val,by simp [fixSupport,hj]⟩
  left_inv p := by
    funext j
    apply Subtype.ext
    by_cases hj : j=i
    · subst j
      have he : (p i).val=a.val := by simpa [fixSupport] using (p i).property
      simpa using he.symm
    · simp [hj,unfix]
  right_inv r := by
    funext j
    apply Subtype.ext
    simp [j.property,unfix]

omit [Fintype I] [∀ i,DecidableEq (α i)] in
theorem branchRest_value (F : ∀ i,Finset (α i)) (i : I) (a : {a // a∈F i})
    (r : ∀ j : {j // j≠i},{z // z∈F j.val}) :
    unfix F i a ((branchRest F i a).symm r)=(splitDraw i).symm (r,a) := by
  funext j
  apply Subtype.ext
  by_cases hj : j=i
  · subst j
    simp [branchRest,unfix,splitDraw]
  · simp [branchRest,unfix,splitDraw,hj]

omit [∀ i,DecidableEq (α i)] in
theorem conditionalBranch_mean (F : ∀ i,Finset (α i)) (i : I)
    (f : SupportAssignment F→ℝ) :
    uniformMean f =
      uniformMean (fun a : {a // a∈F i}=>
        uniformMean (fun p : SupportAssignment (fixSupport F i a)=>f (unfix F i a p))) := by
  classical
  let e : SupportAssignment F ≃
      ({a // a∈F i} × (∀ j : {j // j≠i},{a // a∈F j.val})) :=
    (splitDraw i).trans (Equiv.prodComm _ _)
  rw [uniformMean_equiv e,uniformMean_prod]
  congr 1
  funext a
  rw [uniformMean_equiv (branchRest F i a)]
  congr 1
  funext r
  rw [branchRest_value]
  rfl

def supportValues {F : ∀ i,Finset (α i)} (g : SupportAssignment F) : ∀ i,α i :=
  fun i=>(g i).val

def supportedList {i : I} (F : Finset (α i)) (order : List (α i)) : List {a // a∈F} :=
  order.filterMap fun a=>if h : a∈F then some ⟨a,h⟩ else none

omit [Fintype I] [DecidableEq I] in
theorem supportedList_mem {i : I} (F : Finset (α i)) (order : List (α i))
    (a : {a // a∈F}) (ha : a.val∈order) : a∈supportedList F order := by
  apply List.mem_filterMap.mpr
  exact ⟨a.val,ha,by simp [a.property]⟩

def chooseCoordinate (order : ∀ i,List (α i)) (eval : ∀ F : ∀ i,Finset (α i),SupportAssignment F→ℚ)
    (F : ∀ i,Finset (α i)) (i : I) (base : SupportAssignment F) :
    Option {a // a∈F i} :=
  argmax (fun a=>eval (fixSupport F i a) (fixedBase F i a base))
    (supportedList (F i) (order i))

theorem chooseCoordinate_correct
    (order : ∀ i,List (α i)) (horder : ∀ i a,a∈order i)
    (eval : ∀ F : ∀ i,Finset (α i),SupportAssignment F→ℚ)
    (score : (∀ i,α i)→ℝ)
    (heval : ∀ F base,(eval F base : ℝ)=
      uniformMean (fun g : SupportAssignment F=>score (supportValues g)))
    (F : ∀ i,Finset (α i)) (i : I) (base : SupportAssignment F) :
    ∃ a,chooseCoordinate order eval F i base=some a ∧
      uniformMean (fun g : SupportAssignment F=>score (supportValues g))≤
        uniformMean (fun g : SupportAssignment (fixSupport F i a)=>score (supportValues g)) := by
  classical
  let _ : Nonempty {a // a∈F i} := ⟨base i⟩
  have hne : (supportedList (F i) (order i))≠[] := by
    intro he
    have hm : base i∈(supportedList (F i) (order i)) := supportedList_mem _ _ _ (horder i _)
    simp [he] at hm
  obtain ⟨a,ha⟩:=argmax_some (fun a=>eval (fixSupport F i a) (fixedBase F i a base)) hne
  refine ⟨a,ha,?_⟩
  have hm:= (argmax_mem_max _ ha).2
  rw [conditionalBranch_mean F i]
  have hpoint (q : {a // a∈F i}) :
      uniformMean (fun g : SupportAssignment (fixSupport F i q)=>score (supportValues (unfix F i q g)))≤
        uniformMean (fun g : SupportAssignment (fixSupport F i a)=>score (supportValues g)) := by
    have heq (g : SupportAssignment (fixSupport F i q)) :
        supportValues (unfix F i q g)=supportValues g := rfl
    simp_rw [heq]
    rw [←heval _ (fixedBase F i q base),←heval _ (fixedBase F i a base)]
    exact_mod_cast hm q (supportedList_mem _ _ q (horder i _))
  exact (uniformMean_mono hpoint).trans_eq (uniformMean_const _)

def chooseAll (order : ∀ i,List (α i)) (eval : ∀ F : ∀ i,Finset (α i),SupportAssignment F→ℚ) :
    (F : ∀ i,Finset (α i))→SupportAssignment F→List I→SupportAssignment F
  | _F,base,[]=>base
  | F,base,i::xs=>
    match chooseCoordinate order eval F i base with
    | none=>base
    | some a=>unfix F i a (chooseAll order eval (fixSupport F i a) (fixedBase F i a base) xs)

theorem chooseAll_correct
    (order : ∀ i,List (α i)) (horder : ∀ i a,a∈order i)
    (eval : ∀ F : ∀ i,Finset (α i),SupportAssignment F→ℚ)
    (score : (∀ i,α i)→ℝ)
    (heval : ∀ F base,(eval F base : ℝ)=
      uniformMean (fun g : SupportAssignment F=>score (supportValues g)))
    (F : ∀ i,Finset (α i)) (base : SupportAssignment F) (xs : List I)
    (hfixed : ∀ i,i∉xs→∀ a b : {a // a∈F i},a=b) :
    uniformMean (fun g : SupportAssignment F=>score (supportValues g))≤
      score (supportValues (chooseAll order eval F base xs)) := by
  classical
  induction xs generalizing F with
  | nil=>
    have he (g : SupportAssignment F) : g=base := by
      funext i
      exact hfixed i (by simp) _ _
    let _ : Nonempty (SupportAssignment F) := ⟨base⟩
    simp_rw [he]
    rw [uniformMean_const]
  | cons i xs ih=>
    obtain ⟨a,ha,hm⟩:=chooseCoordinate_correct order horder eval score heval F i base
    have hf : ∀ j,j∉xs→∀ a' b' : {z // z∈fixSupport F i a j},a'=b' := by
      intro j hj a' b'
      by_cases he : j=i
      · subst j
        apply Subtype.ext
        have h1 : a'.val=a.val := by simpa [fixSupport] using a'.property
        have h2 : b'.val=a.val := by simpa [fixSupport] using b'.property
        exact h1.trans h2.symm
      · have hnot : j∉i::xs := by simp [he,hj]
        have h1 : a'.val∈F j := by simpa [fixSupport,he] using a'.property
        have h2 : b'.val∈F j := by simpa [fixSupport,he] using b'.property
        apply Subtype.ext
        have hh := hfixed j hnot ⟨a'.val,h1⟩ ⟨b'.val,h2⟩
        exact congrArg (fun z : {z // z∈F j}=>z.val) hh
    have hh := ih (fixSupport F i a) (fixedBase F i a base) hf
    simp only [chooseAll,ha]
    exact hm.trans hh

end SharpSparseBases.Algorithm
