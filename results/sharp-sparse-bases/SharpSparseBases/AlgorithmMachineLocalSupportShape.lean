module
public import SharpSparseBases.AlgorithmGridFix
public import SharpSparseBases.AlgorithmMachineLocalAssignments
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
universe u v
variable {I:Type u} {α:I→Type v} [Fintype I] [DecidableEq I]
  [∀i,Fintype (α i)] [∀i,DecidableEq (α i)]

def FullOrSingleton (S:∀i,Finset (α i)):Prop:=
  ∀i,S i=Finset.univ ∨ ∃a:α i,S i={a}

omit [Fintype I] [DecidableEq I] [∀i,DecidableEq (α i)] in
theorem full_support_shape:FullOrSingleton (fun i=>Finset.univ (α:=α i)):=fun _=>Or.inl rfl

omit [Fintype I] [∀i,DecidableEq (α i)] in
theorem fix_support_shape {S:∀i,Finset (α i)} (h:FullOrSingleton S) (i:I) (a:{a//a∈S i}):
    FullOrSingleton (fixSupport S i a):=by
  intro j
  by_cases hj:j=i
  · subst j;exact Or.inr ⟨a.val,by simp [fixSupport]⟩
  · rw [show fixSupport S i a j=S j by simp [fixSupport,hj]]
    exact h j

/-- Local support rank decoder with the actual externally ordered alphabet.
A free coordinate visits every alphabet rank; a fixed coordinate has precisely
one iterator state and always reads its retained rank. -/
def rankSupport {A:Type v} {n:ℕ} (e:A≃Fin n) (fixed:Option A):Finset A :=
  match fixed with
  | none => Finset.univ.map e.symm.toEmbedding
  | some a => {a}

def rankRadix (n:ℕ) {A:Type v} (fixed:Option A):ℕ:=if fixed.isSome then 1 else n

def rankValue {A:Type v} {n:ℕ} (e:A≃Fin n) (fixed:Option A):
    Fin (rankRadix n fixed)→A :=
  match fixed with
  | none=>fun x=>e.symm (Fin.cast (by simp [rankRadix]) x)
  | some a=>fun _=>a

theorem rankValue_mem {A:Type v} {n:ℕ} (e:A≃Fin n) (fixed:Option A)
    (x:Fin (rankRadix n fixed)):rankValue e fixed x∈rankSupport e fixed:=by
  cases fixed <;> simp [rankValue,rankSupport]

def rankSupportEquiv {A:Type v} {n:ℕ} (e:A≃Fin n) (fixed:Option A):
    Fin (rankRadix n fixed) ≃ {a//a∈rankSupport e fixed} where
  toFun x:=⟨rankValue e fixed x,rankValue_mem e fixed x⟩
  invFun a:= match fixed with
    | none=>Fin.cast (by simp [rankRadix]) (e a.val)
    | some x=>⟨0,by simp [rankRadix]⟩
  left_inv x:=by
    cases fixed with
    | none=>simp [rankValue]
    | some a=>
      apply Fin.ext
      change 0=x.val
      have hx:x.val<1:=by simpa [rankRadix] using x.isLt
      omega
  right_inv a:=by
    apply Subtype.ext
    cases fixed with
    | none=>simp [rankValue]
    | some x=>have h:a.val=x:=by simpa [rankSupport] using a.property
              simp [rankValue,h]

theorem rankValue_rank {A:Type v} {n:ℕ} (e:A≃Fin n) (fixed:Option A)
    (x:Fin (rankRadix n fixed)):
    (e (rankValue e fixed x)).val=match fixed with | none=>x.val | some a=>(e a).val := by
  cases fixed <;> simp [rankValue]

end SharpSparseBases.Algorithm
