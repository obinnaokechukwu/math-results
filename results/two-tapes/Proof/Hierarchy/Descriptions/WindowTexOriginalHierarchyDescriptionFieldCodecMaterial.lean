module
public import WindowTexOriginalHierarchyDescriptionPrefixMaterial
public import WindowTexOriginalHierarchyOrdinaryPhysicalRowsMaterial
public import WindowTexActualSelectedFixedFiniteControlMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- A natural field is written as that many one bits and a zero.
The fixed description may be inefficient in length; the diagonal
bound is allowed a constant depending on its exact fixed code. -/
def texHierarchyDescriptionFieldsEncodeMaterial : List Nat→List Bool
  | []=>[]
  | x::tail=>List.replicate x true++false::texHierarchyDescriptionFieldsEncodeMaterial tail

def texHierarchyDescriptionFieldsDecodeMaterial : Nat→List Bool→Option (List Nat×List Bool)
  | 0,words=>some ([],words)
  | n+1,words=>match texHierarchyUnaryDescriptionHeaderMaterial words with
    | none=>none
    | some (head,rest)=>match texHierarchyDescriptionFieldsDecodeMaterial n rest with
      | none=>none
      | some (tail,suffix)=>some (head::tail,suffix)

/-- The unary field grammar is self-delimiting, including zero fields;
a known-length description record decodes exactly, leaving all later
bits untouched. -/
theorem texHierarchyDescriptionFieldsRoundTripMaterial (fields : List Nat) (suffix : List Bool):
    texHierarchyDescriptionFieldsDecodeMaterial fields.length
      (texHierarchyDescriptionFieldsEncodeMaterial fields++suffix)=some (fields,suffix):=by
  induction fields with
  | nil=>rfl
  | cons head tail ih=>
    simp only [List.length_cons,texHierarchyDescriptionFieldsEncodeMaterial,List.append_assoc,List.cons_append,
      texHierarchyDescriptionFieldsDecodeMaterial,texHierarchyUnaryDescriptionHeaderExactMaterial,ih]

/-- Every ordinary two-tape instruction uses five natural fields:
next state, the two overwritten symbols, and the two unit moves.
This is the row grammar used for the binary description. -/
def texHierarchyTwoTapeInstructionFieldsMaterial {q a : Nat}
    (row : TexHierarchyOrdinaryInstructionMaterial 2 (Fin q) (Fin a)):List Nat:=
  [row.state.val,(row.write 0).val,(row.write 1).val,
    (texActualOriginalMotionFinEquivMaterial (row.move 0)).val,
    (texActualOriginalMotionFinEquivMaterial (row.move 1)).val]

/-- Reject malformed rows and symbols/states outside their finite
carrier. The two physical motions must be in the original three-way
alphabet, so a description cannot smuggle an unbounded move. -/
def texHierarchyTwoTapeInstructionDecodeMaterial (q a : Nat):
    List Nat→Option (TexHierarchyOrdinaryInstructionMaterial 2 (Fin q) (Fin a))
  | [state,left,right,moveA,moveB]=>
    if good : state<q ∧ left<a ∧ right<a ∧ moveA<3 ∧ moveB<3 then
      some ⟨⟨state,good.1⟩,fun i=>if i=0 then ⟨left,good.2.1⟩ else ⟨right,good.2.2.1⟩,
        fun i=>if i=0 then texActualOriginalMotionFinEquivMaterial.symm ⟨moveA,good.2.2.2.1⟩
          else texActualOriginalMotionFinEquivMaterial.symm ⟨moveB,good.2.2.2.2⟩⟩
    else none
  | _=>none

theorem texHierarchyOrdinaryInstructionExtMaterial {p : Nat} {Q Sym : Type}
    {r s : TexHierarchyOrdinaryInstructionMaterial p Q Sym}
    (state : r.state=s.state) (write : r.write=s.write) (move : r.move=s.move):r=s:=by
  cases r
  cases s
  cases state
  cases write
  cases move
  rfl

/-- Each literal finite two-tape table row is recovered exactly by
the selected description grammar, including both write words and
both physical motions. No semantic oracle is involved. -/
theorem texHierarchyTwoTapeInstructionRoundTripMaterial {q a : Nat}
    (row : TexHierarchyOrdinaryInstructionMaterial 2 (Fin q) (Fin a)):
    texHierarchyTwoTapeInstructionDecodeMaterial q a (texHierarchyTwoTapeInstructionFieldsMaterial row)=some row :=by
  let state:=row.state.val
  let w0:=(row.write 0).val
  let w1:=(row.write 1).val
  let m0:=(texActualOriginalMotionFinEquivMaterial (row.move 0)).val
  let m1:=(texActualOriginalMotionFinEquivMaterial (row.move 1)).val
  have good : state<q ∧ w0<a ∧ w1<a ∧ m0<3 ∧ m1<3:=
    ⟨row.state.isLt,(row.write 0).isLt,(row.write 1).isLt,
      (texActualOriginalMotionFinEquivMaterial (row.move 0)).isLt,(texActualOriginalMotionFinEquivMaterial (row.move 1)).isLt⟩
  change texHierarchyTwoTapeInstructionDecodeMaterial q a [state,w0,w1,m0,m1]=some row
  change (if h : state<q ∧ w0<a ∧ w1<a ∧ m0<3 ∧ m1<3 then
    some (⟨⟨state,h.1⟩,fun i=>if i=0 then ⟨w0,h.2.1⟩ else ⟨w1,h.2.2.1⟩,
      fun i=>if i=0 then texActualOriginalMotionFinEquivMaterial.symm ⟨m0,h.2.2.2.1⟩
        else texActualOriginalMotionFinEquivMaterial.symm ⟨m1,h.2.2.2.2⟩⟩ :
        TexHierarchyOrdinaryInstructionMaterial 2 (Fin q) (Fin a)) else none)=some row
  rw [dite_eq_left good]
  apply congrArg some
  apply texHierarchyOrdinaryInstructionExtMaterial
  · exact Fin.ext rfl
  · funext i
    have cases2 : ∀ j : Fin 2,j=0∨j=1:=by decide
    rcases cases2 i with eq|eq
    · subst i
      exact Fin.ext rfl
    · subst i
      exact Fin.ext rfl
  · funext i
    have cases2 : ∀ j : Fin 2,j=0∨j=1:=by decide
    rcases cases2 i with eq|eq
    · subst i
      exact texActualOriginalMotionFinEquivMaterial.symm_apply_apply (row.move 0)
    · subst i
      exact texActualOriginalMotionFinEquivMaterial.symm_apply_apply (row.move 1)

end TwoTapes.Physical.Preparation
