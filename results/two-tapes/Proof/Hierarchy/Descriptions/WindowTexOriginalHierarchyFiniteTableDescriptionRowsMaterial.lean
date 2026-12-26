module
public import WindowTexOriginalHierarchyDescriptionFieldCodecMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- One fixed enumeration of every combination read by a two-tape
finite controller: state, left word, right word. No description
depends on any tape contents or running head positions. -/
def texHierarchyTwoTapeRowIndexEquivMaterial (q a : Nat):
    (Fin q×(Fin a×Fin a))≃Fin (q*(a*a)):=
  (Equiv.prodCongr (Equiv.refl (Fin q)) finProdFinEquiv).trans finProdFinEquiv

def texHierarchyTwoTapeScanPairMaterial {a : Nat} (left right : Fin a):Fin 2→Fin a:=
  fun i=>if i=0 then left else right

theorem texHierarchyTwoTapeScanPairExactMaterial {a : Nat} (scan : Fin 2→Fin a):
    texHierarchyTwoTapeScanPairMaterial (scan 0) (scan 1)=scan :=by
  funext i
  have choice : ∀ j : Fin 2,j=0∨j=1:=by decide
  rcases choice i with eq|eq <;> subst i <;> rfl

def texHierarchyFiniteTableDescriptionRowsMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)):List (List Nat):=
  List.ofFn fun i : Fin (q*(a*a))=>
    let triple:=(texHierarchyTwoTapeRowIndexEquivMaterial q a).symm i
    texHierarchyTwoTapeInstructionFieldsMaterial (T triple.1 (texHierarchyTwoTapeScanPairMaterial triple.2.1 triple.2.2))

theorem texHierarchyFiniteTableDescriptionRowLengthMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)):
    (texHierarchyFiniteTableDescriptionRowsMaterial T).length=q*(a*a) :=by
  exact List.length_ofFn

theorem texHierarchyFiniteTableDescriptionEachRowLengthMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)) (row : List Nat)
    (member : row∈texHierarchyFiniteTableDescriptionRowsMaterial T):row.length=5 :=by
  unfold texHierarchyFiniteTableDescriptionRowsMaterial at member
  obtain ⟨i,eq⟩:=List.mem_ofFn.mp member
  rw [←eq]
  rfl

/-- The actual table of a fixed two-tape ordinary machine is decoded
row by row. Selecting the record corresponding to the actual finite
control and two scanned symbols gives exactly its true old write/move
instruction, not any substitute oracle. -/
theorem texHierarchyFiniteTableDescriptionLookupMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)) (state : Fin q) (scan : Fin 2→Fin a):
    let address:=(texHierarchyTwoTapeRowIndexEquivMaterial q a) (state,scan 0,scan 1)
    ((texHierarchyFiniteTableDescriptionRowsMaterial T)[address.val]?).bind
      (texHierarchyTwoTapeInstructionDecodeMaterial q a)=some (T state scan) :=by
  intro address
  let e:=texHierarchyTwoTapeRowIndexEquivMaterial q a
  unfold texHierarchyFiniteTableDescriptionRowsMaterial
  rw [List.getElem?_ofFn,dite_eq_left address.isLt]
  have idx : (⟨address.val,address.isLt⟩:Fin (q*(a*a)))=e (state,scan 0,scan 1):=rfl
  change (some (texHierarchyTwoTapeInstructionFieldsMaterial
    (T (e.symm ⟨address.val,address.isLt⟩).1 (texHierarchyTwoTapeScanPairMaterial
      (e.symm ⟨address.val,address.isLt⟩).2.1 (e.symm ⟨address.val,address.isLt⟩).2.2)))).bind
    (texHierarchyTwoTapeInstructionDecodeMaterial q a)=some (T state scan)
  rw [idx,e.symm_apply_apply]
  change (some (texHierarchyTwoTapeInstructionFieldsMaterial (T state (texHierarchyTwoTapeScanPairMaterial (scan 0) (scan 1))))).bind
    (texHierarchyTwoTapeInstructionDecodeMaterial q a)=some (T state scan)
  rw [texHierarchyTwoTapeScanPairExactMaterial]
  exact texHierarchyTwoTapeInstructionRoundTripMaterial (T state scan)

/-- The description writes consecutive five-field records. A logical
decoder can consume exactly the requested number of records, and
leave the remainder of the description or input untouched. -/
def texHierarchyRowBlocksEncodeMaterial : List (List Nat)→List Bool
  | []=>[]
  | row::tail=>texHierarchyDescriptionFieldsEncodeMaterial row++texHierarchyRowBlocksEncodeMaterial tail

def texHierarchyRowBlocksDecodeMaterial : Nat→List Bool→Option (List (List Nat)×List Bool)
  | 0,words=>some ([],words)
  | n+1,words=>match texHierarchyDescriptionFieldsDecodeMaterial 5 words with
    | none=>none
    | some (row,rest)=>match texHierarchyRowBlocksDecodeMaterial n rest with
      | none=>none
      | some (tail,suffix)=>some (row::tail,suffix)

theorem texHierarchyRowBlocksRoundTripMaterial (rows : List (List Nat)) (suffix : List Bool)
    (valid : ∀ row∈rows,row.length=5):
    texHierarchyRowBlocksDecodeMaterial rows.length (texHierarchyRowBlocksEncodeMaterial rows++suffix)=some (rows,suffix):=by
  induction rows with
  | nil=>rfl
  | cons row tail ih=>
    have first : row.length=5:=valid row (by simp)
    have later : ∀ w∈tail,w.length=5:=fun w mem=>valid w (by simp [mem])
    have block:=texHierarchyDescriptionFieldsRoundTripMaterial row (texHierarchyRowBlocksEncodeMaterial tail++suffix)
    rw [first] at block
    simp only [List.length_cons,texHierarchyRowBlocksEncodeMaterial,List.append_assoc,
      texHierarchyRowBlocksDecodeMaterial,block,ih later]

/-- The *whole literal row bank* has an exact finite binary description
and roundtrip at the fixed count q*a*a. This is an encoding result;
the physical universal interpreter's scanning implementation is
a separate obligation. -/
theorem texHierarchyFiniteTableBinaryRowsRoundTripMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)) (suffix : List Bool):
    texHierarchyRowBlocksDecodeMaterial (q*(a*a))
      (texHierarchyRowBlocksEncodeMaterial (texHierarchyFiniteTableDescriptionRowsMaterial T)++suffix)=
        some (texHierarchyFiniteTableDescriptionRowsMaterial T,suffix) :=by
  rw [←texHierarchyFiniteTableDescriptionRowLengthMaterial T]
  exact texHierarchyRowBlocksRoundTripMaterial _ _ (fun row mem=>texHierarchyFiniteTableDescriptionEachRowLengthMaterial T row mem)

end TwoTapes.Physical.Preparation
