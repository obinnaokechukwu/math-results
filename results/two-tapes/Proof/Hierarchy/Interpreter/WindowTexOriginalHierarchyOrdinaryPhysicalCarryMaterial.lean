module
public import WindowTexOriginalHierarchyOrdinaryPhysicalPhaseRunMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Keep one fixed Boolean from a previously measured comparison
in finite control while another genuine physical bank runs.
It does not change the primitive rows, motions or clock. -/
def texHierarchyOrdinaryCarryTableMaterial {p : Nat} {Q Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym):
    TexHierarchyOrdinaryTableMaterial p (Bool×Q) Sym:=
  fun st xs=>let row:=T st.2 xs
             ⟨(st.1,row.state),row.write,row.move⟩

theorem texHierarchyOrdinaryCarryStepMaterial {p : Nat} {Q Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym)
    (b : Bool) (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym):
    texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryCarryTableMaterial T)
      (texHierarchyOrdinaryRetagMaterial (fun q=>(b,q)) c)=
    texHierarchyOrdinaryRetagMaterial (fun q=>(b,q)) (texHierarchyOrdinaryStepMaterial T c):=rfl

theorem texHierarchyOrdinaryCarryRunMaterial {p : Nat} {Q Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym) (b : Bool)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym) (t : Nat):
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryCarryTableMaterial T)) t
      (texHierarchyOrdinaryRetagMaterial (fun q=>(b,q)) c)=
    texHierarchyOrdinaryRetagMaterial (fun q=>(b,q))
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c):=by
  induction t generalizing c with
  | zero=>rfl
  | succ t ih=>
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryCarryTableMaterial T)) t
      (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryCarryTableMaterial T)
        (texHierarchyOrdinaryRetagMaterial (fun q=>(b,q)) c))=_
    rw [texHierarchyOrdinaryCarryStepMaterial T b c]
    exact ih (texHierarchyOrdinaryStepMaterial T c)

end TwoTapes.Physical.Preparation
