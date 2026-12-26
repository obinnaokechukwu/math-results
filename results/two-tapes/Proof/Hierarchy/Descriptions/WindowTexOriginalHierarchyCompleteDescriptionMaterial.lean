module
public import WindowTexOriginalHierarchyFiniteTableDescriptionRowsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- A typed ordinary two-tape binary-input machine. The finite
answer table can mark any state rejecting, accepting or still
working. The blank and input symbols are actual finite alphabet
members, distinct for the binary input representation. -/
structure TexHierarchyTwoTapeMachineMaterial (q a : Nat) where
  start : Fin q
  blank : Fin a
  inputZero : Fin a
  inputOne : Fin a
  zeroOne : inputZero≠inputOne
  blankZero : blank≠inputZero
  blankOne : blank≠inputOne
  answer : Fin q→Option Bool
  table : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)

/-- All untyped numeral/row material of a binary description;
interpreters must validate finite alphabets, code bounds, answer
status, and every transition row before treating a code as valid. -/
structure TexHierarchyRawTwoTapeDescriptionMaterial where
  q : Nat
  a : Nat
  start : Nat
  blank : Nat
  inputZero : Nat
  inputOne : Nat
  answers : List Nat
  rows : List (List Nat)

def texHierarchyAnswerCodeMaterial : Option Bool→Nat
  | none=>0
  | some false=>1
  | some true=>2

def texHierarchyAnswerDecodeMaterial : Nat→Option (Option Bool)
  | 0=>some none
  | 1=>some (some false)
  | 2=>some (some true)
  | _=>none

theorem texHierarchyAnswerCodeRoundTripMaterial (answer : Option Bool):
    texHierarchyAnswerDecodeMaterial (texHierarchyAnswerCodeMaterial answer)=some answer :=by
  rcases answer with _|b
  · rfl
  · cases b <;> rfl

def texHierarchyRawMachineDescriptionMaterial {q a : Nat} (M : TexHierarchyTwoTapeMachineMaterial q a):
    TexHierarchyRawTwoTapeDescriptionMaterial :=
  ⟨q,a,M.start.val,M.blank.val,M.inputZero.val,M.inputOne.val,
    List.ofFn fun s=>texHierarchyAnswerCodeMaterial (M.answer s),
    texHierarchyFiniteTableDescriptionRowsMaterial M.table⟩

/-- Six header numerals, one answer status per finite control, then
the already proved full binary row bank. No external model data
beyond this bounded finite word is needed to reconstruct a table. -/
def texHierarchyTwoTapeDescriptionEncodeMaterial (D : TexHierarchyRawTwoTapeDescriptionMaterial):List Bool:=
  texHierarchyDescriptionFieldsEncodeMaterial [D.q,D.a,D.start,D.blank,D.inputZero,D.inputOne]++
    texHierarchyDescriptionFieldsEncodeMaterial D.answers++texHierarchyRowBlocksEncodeMaterial D.rows

/-- Parse exactly one finite description word: no suffix is accepted
inside the description. This grammar parser is separate from the
outer self-delimiting prefix parser on the whole binary input x. -/
def texHierarchyTwoTapeDescriptionParseMaterial (e : List Bool):Option TexHierarchyRawTwoTapeDescriptionMaterial:=
  match texHierarchyDescriptionFieldsDecodeMaterial 6 e with
  | some ([q,a,start,blank,inputZero,inputOne],rest)=>
    match texHierarchyDescriptionFieldsDecodeMaterial q rest with
    | some (answers,body)=>
      match texHierarchyRowBlocksDecodeMaterial (q*(a*a)) body with
      | some (rows,[])=>some (⟨q,a,start,blank,inputZero,inputOne,answers,rows⟩ : TexHierarchyRawTwoTapeDescriptionMaterial)
      | _=>none
    | none=>none
  | _=>none

/-- Raw validity is a finite arithmetic and list predicate, not a
supplied execution. It rejects malformed finite carriers, status
codes, row counts, and out-of-range instructions. -/
def TexHierarchyRawDescriptionValidMaterial (D : TexHierarchyRawTwoTapeDescriptionMaterial):Prop:=
  0<D.q ∧ 0<D.a ∧ D.start<D.q ∧ D.blank<D.a ∧ D.inputZero<D.a ∧ D.inputOne<D.a ∧
  D.inputZero≠D.inputOne ∧ D.blank≠D.inputZero ∧ D.blank≠D.inputOne ∧
  D.answers.length=D.q ∧ (∀ field∈D.answers,(texHierarchyAnswerDecodeMaterial field).isSome) ∧
  D.rows.length=D.q*(D.a*D.a) ∧ (∀ row∈D.rows,(texHierarchyTwoTapeInstructionDecodeMaterial D.q D.a row).isSome)

/-- Every actual typed finite two-tape binary-input program supplies
a valid raw finite description, including all ordinary physical
row instructions and all finite-state halting statuses. -/
theorem texHierarchyRawMachineDescriptionValidMaterial {q a : Nat}
    (M : TexHierarchyTwoTapeMachineMaterial q a):
    TexHierarchyRawDescriptionValidMaterial (texHierarchyRawMachineDescriptionMaterial M) :=by
  refine ⟨Nat.zero_lt_of_lt M.start.isLt,Nat.zero_lt_of_lt M.blank.isLt,M.start.isLt,M.blank.isLt,M.inputZero.isLt,
    M.inputOne.isLt,?_,?_,?_,List.length_ofFn,?_,texHierarchyFiniteTableDescriptionRowLengthMaterial M.table,?_⟩
  · intro same
    exact M.zeroOne (Fin.ext same)
  · intro same
    exact M.blankZero (Fin.ext same)
  · intro same
    exact M.blankOne (Fin.ext same)
  · intro field member
    change field∈List.ofFn (fun s=>texHierarchyAnswerCodeMaterial (M.answer s)) at member
    obtain ⟨s,eq⟩:=List.mem_ofFn.mp member
    simp only [←eq,texHierarchyAnswerCodeRoundTripMaterial,Option.isSome_some]
  · intro row member
    change (texHierarchyTwoTapeInstructionDecodeMaterial q a row).isSome=true
    change row∈texHierarchyFiniteTableDescriptionRowsMaterial M.table at member
    unfold texHierarchyFiniteTableDescriptionRowsMaterial at member
    obtain ⟨i,eq⟩:=List.mem_ofFn.mp member
    simp only [←eq,texHierarchyTwoTapeInstructionRoundTripMaterial,Option.isSome_some]

/-- The entire binary header/status/transition table roundtrips on
the exact typed ordinary machine. Thus every such fixed machine
has an explicit valid self-delimitable binary code e; no enumeration
or universal-machine oracle is assumed here. -/
theorem texHierarchyCompleteMachineDescriptionRoundTripMaterial {q a : Nat}
    (M : TexHierarchyTwoTapeMachineMaterial q a):
    texHierarchyTwoTapeDescriptionParseMaterial
      (texHierarchyTwoTapeDescriptionEncodeMaterial (texHierarchyRawMachineDescriptionMaterial M))=
      some (texHierarchyRawMachineDescriptionMaterial M) :=by
  let answers:=List.ofFn (fun s=>texHierarchyAnswerCodeMaterial (M.answer s))
  let rows:=texHierarchyFiniteTableDescriptionRowsMaterial M.table
  let header:=[q,a,M.start.val,M.blank.val,M.inputZero.val,M.inputOne.val]
  let body:=texHierarchyRowBlocksEncodeMaterial rows
  have readHeader:=texHierarchyDescriptionFieldsRoundTripMaterial header
    (texHierarchyDescriptionFieldsEncodeMaterial answers++body)
  have readAnswers:=texHierarchyDescriptionFieldsRoundTripMaterial answers body
  have size : answers.length=q:=List.length_ofFn
  rw [size] at readAnswers
  have readRows:=texHierarchyFiniteTableBinaryRowsRoundTripMaterial M.table []
  have readRows' : texHierarchyRowBlocksDecodeMaterial (q*(a*a)) body=some (rows,[] ):=by
    simpa only [body,rows,List.append_nil] using readRows
  have headerSize : header.length=6:=rfl
  rw [headerSize] at readHeader
  unfold texHierarchyTwoTapeDescriptionParseMaterial
  change (match texHierarchyDescriptionFieldsDecodeMaterial 6
      (texHierarchyDescriptionFieldsEncodeMaterial header++texHierarchyDescriptionFieldsEncodeMaterial answers++body) with
    | some ([q,a,start,blank,inputZero,inputOne],rest)=>
      match texHierarchyDescriptionFieldsDecodeMaterial q rest with
      | some (answers,body)=>match texHierarchyRowBlocksDecodeMaterial (q*(a*a)) body with
        | some (rows,[])=>some (⟨q,a,start,blank,inputZero,inputOne,answers,rows⟩ : TexHierarchyRawTwoTapeDescriptionMaterial)
        | _=>none
      | none=>none
    | _=>none)=_
  rw [List.append_assoc,readHeader]
  change (match texHierarchyDescriptionFieldsDecodeMaterial q (texHierarchyDescriptionFieldsEncodeMaterial answers++body) with
    | some (answers,body)=>match texHierarchyRowBlocksDecodeMaterial (q*(a*a)) body with
      | some (rows,[])=>some (⟨q,a,M.start.val,M.blank.val,M.inputZero.val,M.inputOne.val,answers,rows⟩ : TexHierarchyRawTwoTapeDescriptionMaterial)
      | _=>none
    | none=>none)=_
  rw [readAnswers]
  change (match texHierarchyRowBlocksDecodeMaterial (q*(a*a)) body with
    | some (rows,[])=>some (⟨q,a,M.start.val,M.blank.val,M.inputZero.val,M.inputOne.val,answers,rows⟩ : TexHierarchyRawTwoTapeDescriptionMaterial)
    | _=>none)=_
  rw [readRows']
  rfl

end TwoTapes.Physical.Preparation
