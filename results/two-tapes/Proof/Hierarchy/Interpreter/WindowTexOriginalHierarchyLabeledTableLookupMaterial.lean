module
public import WindowTexOriginalHierarchyFiniteTableDescriptionRowsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- A finite table key is the three unary-coded natural fields:
current state, scanned left word, scanned right word. Explicit
labels permit a fixed interpreter to search sequentially using
unary comparison instead of embedding a numerical row index
in its finite control. The payload is the actual five-field row. -/
abbrev TexHierarchyLabeledKeyMaterial:=Nat×Nat×Nat
abbrev TexHierarchyLabeledRowMaterial:=TexHierarchyLabeledKeyMaterial×List Nat

def texHierarchyLabeledTableRowsMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)):
    List TexHierarchyLabeledRowMaterial :=
  List.ofFn fun i : Fin (q*(a*a))=>
    let triple:=(texHierarchyTwoTapeRowIndexEquivMaterial q a).symm i
    ((triple.1.val,triple.2.1.val,triple.2.2.val),
      texHierarchyTwoTapeInstructionFieldsMaterial
        (T triple.1 (texHierarchyTwoTapeScanPairMaterial triple.2.1 triple.2.2)))

/-- Sequential search of the explicit finite records. This is the
logical lookup contract for the physical interpreter's measured
three-key comparison sweeps, not a constant-time lookup oracle. -/
def texHierarchyLabeledLookupMaterial (key : TexHierarchyLabeledKeyMaterial):
    List TexHierarchyLabeledRowMaterial → Option (List Nat)
  | []=>none
  | row::rest=>if row.1=key then some row.2 else texHierarchyLabeledLookupMaterial key rest

theorem texHierarchyLabeledLookupPresentMaterial (key : TexHierarchyLabeledKeyMaterial) (payload : List Nat)
    (rows : List TexHierarchyLabeledRowMaterial)
    (present : (key,payload)∈rows)
    (unique : ∀ row∈rows,row.1=key → row.2=payload):
    texHierarchyLabeledLookupMaterial key rows=some payload :=by
  induction rows with
  | nil=>simp at present
  | cons head tail ih=>
    by_cases found : head.1=key
    · rw [texHierarchyLabeledLookupMaterial,ite_eq_left found,unique head List.mem_cons_self found]
    · rw [texHierarchyLabeledLookupMaterial,ite_eq_right found]
      have later : (key,payload)∈tail:=by
        rcases List.mem_cons.mp present with eq|eq
        · have same : head.1=key:=(congrArg Prod.fst eq).symm
          exact False.elim (found same)
        · exact eq
      exact ih later (fun r mem=>unique r (List.mem_cons_of_mem head mem))

/-- Each queried actual finite combination has exactly its own
row payload in the labeled table, and the selected logical lookup
decodes that actual ordinary physical instruction. -/
theorem texHierarchyLabeledTableLookupActualMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)) (state : Fin q) (scan : Fin 2 → Fin a):
    let key:=(state.val,(scan 0).val,(scan 1).val)
    (texHierarchyLabeledLookupMaterial key (texHierarchyLabeledTableRowsMaterial T)).bind
      (texHierarchyTwoTapeInstructionDecodeMaterial q a)=some (T state scan) :=by
  intro key
  let e:=texHierarchyTwoTapeRowIndexEquivMaterial q a
  let payload:=texHierarchyTwoTapeInstructionFieldsMaterial (T state scan)
  let idx:=e (state,scan 0,scan 1)
  have present : (key,payload)∈texHierarchyLabeledTableRowsMaterial T :=by
    unfold texHierarchyLabeledTableRowsMaterial
    apply List.mem_ofFn.mpr
    refine ⟨idx,?_⟩
    change (((e.symm (e (state,scan 0,scan 1))).1.val,
      (e.symm (e (state,scan 0,scan 1))).2.1.val,(e.symm (e (state,scan 0,scan 1))).2.2.val),
      texHierarchyTwoTapeInstructionFieldsMaterial (T (e.symm (e (state,scan 0,scan 1))).1
        (texHierarchyTwoTapeScanPairMaterial (e.symm (e (state,scan 0,scan 1))).2.1
          (e.symm (e (state,scan 0,scan 1))).2.2)))=(key,payload)
    rw [e.symm_apply_apply,texHierarchyTwoTapeScanPairExactMaterial]
  have unique : ∀ row∈texHierarchyLabeledTableRowsMaterial T,row.1=key → row.2=payload:=by
    intro row member selected
    unfold texHierarchyLabeledTableRowsMaterial at member
    obtain ⟨i,eq⟩:=List.mem_ofFn.mp member
    let triple:=e.symm i
    have rowEq : ((triple.1.val,triple.2.1.val,triple.2.2.val),
        texHierarchyTwoTapeInstructionFieldsMaterial (T triple.1 (texHierarchyTwoTapeScanPairMaterial triple.2.1 triple.2.2)))=row:=eq
    have keyEq : (triple.1.val,triple.2.1.val,triple.2.2.val)=key:=(congrArg Prod.fst rowEq).trans selected
    have stateEq : triple.1=state:=Fin.ext (congrArg Prod.fst keyEq)
    have leftEq : triple.2.1=scan 0:=Fin.ext (congrArg (fun z=>z.2.1) keyEq)
    have rightEq : triple.2.2=scan 1:=Fin.ext (congrArg (fun z=>z.2.2) keyEq)
    rw [←rowEq]
    change texHierarchyTwoTapeInstructionFieldsMaterial (T triple.1 (texHierarchyTwoTapeScanPairMaterial triple.2.1 triple.2.2))=payload
    rw [stateEq,leftEq,rightEq,texHierarchyTwoTapeScanPairExactMaterial]
  have chosen:=texHierarchyLabeledLookupPresentMaterial key payload (texHierarchyLabeledTableRowsMaterial T) present unique
  rw [chosen]
  change texHierarchyTwoTapeInstructionDecodeMaterial q a payload=some (T state scan)
  exact texHierarchyTwoTapeInstructionRoundTripMaterial (T state scan)

end TwoTapes.Physical.Preparation
