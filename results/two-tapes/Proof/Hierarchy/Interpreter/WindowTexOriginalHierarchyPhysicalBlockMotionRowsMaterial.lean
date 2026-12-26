module
public import WindowTexOriginalHierarchyPhysicalUnaryClockCopyRowsMaterial
public import WindowTexOriginalHierarchyDescriptionFieldCodecMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- Finite physical decoding of the three literal motion codes
0=left, 1=stay, 2=right. The unary code tape is read-only and
its head genuinely restored; no unbounded value is in control. -/
def texHierarchyPhysicalMotionDecodeTableMaterial {p : Nat} (code : Fin p) :
    TexHierarchyOrdinaryTableMaterial p (Fin 4⊕TwoTapes.StagedDecoder.Motion) (Option Bool) :=
  fun st xs=>match st with
    | .inr m=>⟨.inr m,xs,fun _=>.stay⟩
    | .inl q=>
      if q=0 then
        if xs code=some true then ⟨.inl 1,xs,fun i=>if i=code then .right else .stay⟩
        else ⟨.inr .left,xs,fun _=>.stay⟩
      else if q=1 then
        if xs code=some true then ⟨.inl 2,xs,fun i=>if i=code then .right else .stay⟩
        else ⟨.inr .stay,xs,fun i=>if i=code then .left else .stay⟩
      else if q=2 then ⟨.inl 3,xs,fun i=>if i=code then .left else .stay⟩
      else ⟨.inr .right,xs,fun i=>if i=code then .left else .stay⟩

/-- Movement of an encoded working head by one fixed-width block
is driven by the actual unary width template. The motion tag
is only one of the three finite directions. The width head
then returns read-only to its own sentinel. -/
def texHierarchyPhysicalBlockWidthTableMaterial {p : Nat} (width work : Fin p) :
    TexHierarchyOrdinaryTableMaterial p (TwoTapes.StagedDecoder.Motion×Fin 3) (Option Bool) :=
  fun st xs=>
    if st.2=0 then
      if xs width=some true then
        ⟨st,xs,fun i=>if i=width then .right else if i=work then st.1 else .stay⟩
      else ⟨(st.1,1),xs,fun i=>if i=width then .left else .stay⟩
    else if st.2=1 then
      if xs width=some true then ⟨st,xs,fun i=>if i=width then .left else .stay⟩
      else ⟨(st.1,2),xs,fun i=>if i=width then .right else .stay⟩
    else ⟨st,xs,fun _=>.stay⟩

theorem texHierarchyPhysicalBlockWidthAdvanceRowMaterial {p : Nat} (width work : Fin p) (m : TwoTapes.StagedDecoder.Motion)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (TwoTapes.StagedDecoder.Motion×Fin 3) (Option Bool))
    (mode : c.state=(m,0)) (mark : c.tape (width,c.heads width)=some true):
    texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalBlockWidthTableMaterial width work) c=
      ⟨(m,0),fun i=>c.heads i+((if i=width then .right else if i=work then m else .stay):TwoTapes.StagedDecoder.Motion).offset,c.tape⟩:=by
  have row : texHierarchyPhysicalBlockWidthTableMaterial width work c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨(m,0),texHierarchyOrdinaryScanMaterial c,fun i=>if i=width then .right else if i=work then m else .stay⟩:=by
    simp [texHierarchyPhysicalBlockWidthTableMaterial,mode,texHierarchyOrdinaryScanMaterial,mark]
  exact texHierarchyOrdinaryEchoMoveStepMaterial _ c _ _ row

theorem texHierarchyPhysicalBlockWidthDelimiterRowMaterial {p : Nat} (width work : Fin p) (m : TwoTapes.StagedDecoder.Motion)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (TwoTapes.StagedDecoder.Motion×Fin 3) (Option Bool))
    (mode : c.state=(m,0)) (delimiter : c.tape (width,c.heads width)=some false):
    texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalBlockWidthTableMaterial width work) c=
      ⟨(m,1),fun i=>c.heads i+((if i=width then .left else .stay):TwoTapes.StagedDecoder.Motion).offset,c.tape⟩:=by
  have row : texHierarchyPhysicalBlockWidthTableMaterial width work c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨(m,1),texHierarchyOrdinaryScanMaterial c,fun i=>if i=width then .left else .stay⟩:=by
    simp [texHierarchyPhysicalBlockWidthTableMaterial,mode,texHierarchyOrdinaryScanMaterial,delimiter]
  exact texHierarchyOrdinaryEchoMoveStepMaterial _ c _ _ row

theorem texHierarchyPhysicalBlockWidthRewindRowMaterial {p : Nat} (width work : Fin p) (m : TwoTapes.StagedDecoder.Motion)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (TwoTapes.StagedDecoder.Motion×Fin 3) (Option Bool))
    (mode : c.state=(m,1)) (mark : c.tape (width,c.heads width)=some true):
    texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalBlockWidthTableMaterial width work) c=
      ⟨(m,1),fun i=>c.heads i+((if i=width then .left else .stay):TwoTapes.StagedDecoder.Motion).offset,c.tape⟩:=by
  have row : texHierarchyPhysicalBlockWidthTableMaterial width work c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨(m,1),texHierarchyOrdinaryScanMaterial c,fun i=>if i=width then .left else .stay⟩:=by
    simp [texHierarchyPhysicalBlockWidthTableMaterial,mode,texHierarchyOrdinaryScanMaterial,mark]
  exact texHierarchyOrdinaryEchoMoveStepMaterial _ c _ _ row

theorem texHierarchyPhysicalBlockWidthHomeRowMaterial {p : Nat} (width work : Fin p) (m : TwoTapes.StagedDecoder.Motion)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (TwoTapes.StagedDecoder.Motion×Fin 3) (Option Bool))
    (mode : c.state=(m,1)) (sentinel : c.tape (width,c.heads width)=none):
    texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalBlockWidthTableMaterial width work) c=
      ⟨(m,2),fun i=>c.heads i+((if i=width then .right else .stay):TwoTapes.StagedDecoder.Motion).offset,c.tape⟩:=by
  have row : texHierarchyPhysicalBlockWidthTableMaterial width work c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨(m,2),texHierarchyOrdinaryScanMaterial c,fun i=>if i=width then .right else .stay⟩:=by
    simp [texHierarchyPhysicalBlockWidthTableMaterial,mode,texHierarchyOrdinaryScanMaterial,sentinel]
  exact texHierarchyOrdinaryEchoMoveStepMaterial _ c _ _ row

end TwoTapes.Physical.Preparation
