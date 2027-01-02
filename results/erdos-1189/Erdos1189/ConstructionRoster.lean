module
public import Erdos1189.DigitModel
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Logic.Equiv.Fin.Basic
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- Large bin indices are their actual order of increasing endpoints,
identified by an injection into the finite roster of all retained bins. -/
def patternLargeBins {I:Type*} [DecidableEq I] {b:ℕ}
    (large:Fin b ↪ I) (A:Finset I) : Finset (Fin b) :=
  Finset.univ.filter (fun j=>large j∈A)

/-- The manuscript type: actual retained bin set with at least one
large bin and product of upper endpoints at most x. -/
abbrev ConstructionType {I:Type*} [DecidableEq I] {b:ℕ}
    (large:Fin b ↪ I) (u:I → ℕ) (x:ℕ) :=
  {A:Finset I // (patternLargeBins large A).Nonempty ∧ (∏ a∈A,u a)≤x}

def constructionLast {I:Type*} [DecidableEq I] {b:ℕ}
    {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ} (A:ConstructionType large u x) : Fin b :=
  (patternLargeBins large A.val).max' A.property.1

theorem constructionLast_mem {I:Type*} [DecidableEq I] {b:ℕ}
    {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ} (A:ConstructionType large u x) :
    large (constructionLast A)∈A.val := by
  have hm:constructionLast A∈patternLargeBins large A.val:=Finset.max'_mem (patternLargeBins large A.val) A.property.1
  exact (Finset.mem_filter.mp hm).2

theorem constructionLast_ge {I:Type*} [DecidableEq I] {b:ℕ}
    {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ} (A:ConstructionType large u x)
    (j:Fin b) (hj:large j∈A.val) : j≤constructionLast A := by
  have hj':j∈patternLargeBins large A.val:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
  exact Finset.le_max' (patternLargeBins large A.val) j hj'

/-- Actual tuple of one prime in every bin of a type, including the
small bins. The prime rosters are dependent on the bin. -/
abbrev ConstructionTuple {I:Type*} [DecidableEq I] {b:ℕ}
    {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    (Q:I → Type*) (A:ConstructionType large u x) :=
  ∀ a:↥A.val,Q a.val

/-- Original pattern row identity: type, tuple and copy number. -/
abbrev ConstructionPattern {I:Type*} [DecidableEq I] {b:ℕ}
    {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    (Q:I → Type*) (w:ConstructionType large u x → ℕ) :=
  Σ A:ConstructionType large u x,ConstructionTuple Q A × Fin (w A)

/-- All auxiliary and bin-prime first-digit coordinates. Distinctness
of their actual prime labels is imposed in the arithmetic construction. -/
inductive ConstructionCoordinate (I:Type u) (Q:I → Type v) (h b:ℕ)
  | root
  | code (a:I) (v:Fin h)
  | switch (j:Fin b)
  | prime (a:I) (q:Q a)

def constructionCoordinateEquiv {I:Type*} {Q:I → Type*} {h b:ℕ} :
    ConstructionCoordinate I Q h b ≃ Unit ⊕ (I × Fin h) ⊕ Fin b ⊕ (Σ a:I,Q a) where
  toFun
    | .root=>.inl ()
    | .code a v=>.inr (.inl (a,v))
    | .switch j=>.inr (.inr (.inl j))
    | .prime a q=>.inr (.inr (.inr ⟨a,q⟩))
  invFun
    | .inl _=>.root
    | .inr (.inl (a,v))=>.code a v
    | .inr (.inr (.inl j))=>.switch j
    | .inr (.inr (.inr ⟨a,q⟩))=>.prime a q
  left_inv := by intro c;cases c <;> rfl
  right_inv := by
    intro c
    rcases c with c|c
    · cases c; rfl
    · rcases c with c|c
      · rcases c with ⟨a,v⟩; rfl
      · rcases c with j|c
        · rfl
        · rcases c with ⟨a,q⟩; rfl

instance {I:Type*} [DecidableEq I] {Q:I → Type*} [∀ a,DecidableEq (Q a)] {h b:ℕ} :
    DecidableEq (ConstructionCoordinate I Q h b) := fun c c' =>
  decidable_of_iff (constructionCoordinateEquiv c=constructionCoordinateEquiv c')
    ⟨fun e=>constructionCoordinateEquiv.injective e,congrArg constructionCoordinateEquiv⟩

instance {I:Type*} [Fintype I] {Q:I → Type*} [∀ a,Fintype (Q a)] {h b:ℕ} :
    Fintype (ConstructionCoordinate I Q h b) :=
  Fintype.ofEquiv _ constructionCoordinateEquiv.symm

def constructionAlphabet {I:Type*} {Q:I → Type*} {h b:ℕ}
    (root:ℕ) (s:I → Fin h → ℕ) (t:Fin b → ℕ) (p:∀ a,Q a → ℕ) :
    ConstructionCoordinate I Q h b → ℕ
  | .root=>root
  | .code a v=>s a v
  | .switch j=>t j
  | .prime a q=>p a q

/-- The exact support of a pattern row is the image of its actual tuple
of distinct bin coordinates. -/
def constructionPatternSupport {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,DecidableEq (Q a)] {b h:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} (r:ConstructionPattern Q w) :
    Finset (ConstructionCoordinate I Q h b) :=
  r.1.val.attach.image (fun a=>.prime a.val (r.2.1 a))

theorem constructionPatternSupport_card {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,DecidableEq (Q a)] {b h:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} (r:ConstructionPattern Q w) :
    (constructionPatternSupport (h:=h) r).card=r.1.val.card := by
  unfold constructionPatternSupport
  rw [Finset.card_image_of_injOn,Finset.card_attach]
  intro a _ a' _ he
  exact Subtype.ext (by injection he)

/-- All pattern labels whose last large bin is j; their number is
exactly W_j^*. The same labels are used for every tuple. -/
abbrev ConstructionLabel {I:Type*} [DecidableEq I] {b:ℕ}
    {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    (w:ConstructionType large u x → ℕ) (j:Fin b) :=
  Σ A:{A:ConstructionType large u x // constructionLast A=j},Fin (w A.val)

noncomputable def constructionWstar {I:Type*} [Fintype I] [DecidableEq I] {b:ℕ}
    {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    (w:ConstructionType large u x → ℕ) (j:Fin b) : ℕ :=
  Fintype.card (ConstructionLabel w j)

noncomputable def constructionLabelIndex {I:Type*} [Fintype I] [DecidableEq I] {b:ℕ}
    {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    (w:ConstructionType large u x → ℕ) (j:Fin b) :
    ConstructionLabel w j ≃ Fin (constructionWstar w j) :=
  Fintype.equivFin _

/-- The five control row blocks, with exactly the multiplicities in
the manuscript table. The final block includes only j≤i. -/
abbrev ConstructionControl {I:Type*} {Q:I → Type*} {h b:ℕ}
    (large:Fin b ↪ I) (root:ℕ) (s:I → Fin h → ℕ) (t:Fin b → ℕ)
    (l:I → ℕ) (D:ℕ) (c:∀ a,Q a → Fin h → ℕ) (W:Fin b → ℕ) :=
  Fin (root-b) ⊕
  (Σ a:I,Σ v:Fin h,Fin (s a v-l a)) ⊕
  (Σ i:Fin b,Fin (t i-1)) ⊕
  (Σ a:I,Σ q:Q a,Σ v:Fin h,Fin (c a q v)) ⊕
  (Σ i:Fin b,Σ j:{j:Fin b // j≤i},Σ _q:Q (large j.val),
    Fin (D-W j.val-(if j.val<i then 1 else 0)))

/-- Literal support of each physical control row. -/
def constructionControlSupport {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,DecidableEq (Q a)] {h b:ℕ}
    {large:Fin b ↪ I} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ} :
    ConstructionControl large root s t l D c W →
      Finset (ConstructionCoordinate I Q h b)
  | .inl _=>{.root}
  | .inr (.inl ⟨a,v,_⟩)=>{.code a v}
  | .inr (.inr (.inl ⟨i,_⟩))=>{.root,.switch i}
  | .inr (.inr (.inr (.inl ⟨a,q,v,_⟩)))=>{.code a v,.prime a q}
  | .inr (.inr (.inr (.inr ⟨i,j,q,_⟩)))=>{.switch i,.prime (large j.val) q}

abbrev ConstructionRow {I:Type*} [DecidableEq I] {Q:I → Type*} {h b:ℕ}
    {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    (w:ConstructionType large u x → ℕ) (root:ℕ) (s:I → Fin h → ℕ) (t:Fin b → ℕ)
    (l:I → ℕ) (D:ℕ) (c:∀ a,Q a → Fin h → ℕ) (W:Fin b → ℕ) :=
  ConstructionPattern Q w ⊕ ConstructionControl large root s t l D c W

def constructionRowSupport {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,DecidableEq (Q a)] {h b:ℕ}
    {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ} {w:ConstructionType large u x → ℕ}
    {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ} :
    ConstructionRow w root s t l D c W →
      Finset (ConstructionCoordinate I Q h b)
  | .inl r=>constructionPatternSupport r
  | .inr r=>constructionControlSupport r

end Erdos1189
