module
public import WindowTexOriginalHierarchyPhysicalBlockMotionRowsMaterial
public import WindowTexOriginalHierarchyOrdinaryVirtualScheduleMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

def texHierarchyPhysicalMotionDecodePaidMaterial : TwoTapes.StagedDecoder.Motion→Nat
  | .left=>1
  | .stay=>2
  | .right=>4

/-- The genuine finite unary motion decoder restores its head and
returns the exact selected original three-way TwoTapes.StagedDecoder.Motion. It uses
only the actual one/two mark code, never a supplied runtime
direction in its row-selection arithmetic. -/
theorem texHierarchyPhysicalMotionDecodeMeasuredMaterial {p : Nat} (code : Fin p)
    (motion : TwoTapes.StagedDecoder.Motion)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 4⊕TwoTapes.StagedDecoder.Motion) (Option Bool))
    (mode : c.state=.inl 0)
    (marks : ∀ j<(texActualOriginalMotionFinEquivMaterial motion).val,c.tape (code,c.heads code+Int.ofNat j)=some true)
    (delimiter : c.tape (code,c.heads code+Int.ofNat (texActualOriginalMotionFinEquivMaterial motion).val)=some false) :
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalMotionDecodeTableMaterial code))
      (texHierarchyPhysicalMotionDecodePaidMaterial motion) c
    out.state=.inr motion ∧ out.heads=c.heads ∧ out.tape=c.tape ∧
    (∀ t<texHierarchyPhysicalMotionDecodePaidMaterial motion,∀ m,
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalMotionDecodeTableMaterial code)) t c).state≠.inr m) :=by
  intro out
  let T:=texHierarchyPhysicalMotionDecodeTableMaterial code
  let step:=texHierarchyOrdinaryStepMaterial T
  cases motion with
  | left=>
    have terminal : c.tape (code,c.heads code)=some false:=by
      change c.tape (code,c.heads code+Int.ofNat 0)=some false at delimiter
      simpa only [Int.ofNat_eq_natCast,Int.natCast_zero,Int.add_zero] using delimiter
    have row : T c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨.inr .left,texHierarchyOrdinaryScanMaterial c,fun _=>.stay⟩:=by
        simp [T,texHierarchyPhysicalMotionDecodeTableMaterial,mode,texHierarchyOrdinaryScanMaterial,terminal]
    have actual : out=step c:=rfl
    have moved : step c=⟨.inr .left,fun i=>c.heads i+0,c.tape⟩:=texHierarchyOrdinaryEchoMoveStepMaterial T c (.inr .left) _ row
    rw [actual,moved]
    refine ⟨rfl,funext (fun _=>Int.add_zero _),rfl,?_⟩
    intro t ht m
    have zero : t=0:=by change t<1 at ht;omega
    subst t
    change c.state≠.inr m
    rw [mode]
    exact Sum.inl_ne_inr
  | stay=>
    have mark : c.tape (code,c.heads code)=some true:=by
      have first:=marks 0 (by decide)
      simpa only [Int.ofNat_eq_natCast,Int.natCast_zero,Int.add_zero] using first
    have endRead : c.tape (code,c.heads code+1)=some false:=delimiter
    have row0 : T c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨.inl 1,texHierarchyOrdinaryScanMaterial c,fun i=>if i=code then .right else .stay⟩:=by
        simp [T,texHierarchyPhysicalMotionDecodeTableMaterial,mode,texHierarchyOrdinaryScanMaterial,mark]
    let c1:=step c
    have first : c1=⟨.inl 1,fun i=>c.heads i+((if i=code then .right else .stay):TwoTapes.StagedDecoder.Motion).offset,c.tape⟩:=
      texHierarchyOrdinaryEchoMoveStepMaterial T c (.inl 1) _ row0
    have nextEnd : c1.tape (code,c1.heads code)=some false:=by
      rw [first]
      simpa [TwoTapes.StagedDecoder.Motion.offset] using endRead
    have row1 : T c1.state (texHierarchyOrdinaryScanMaterial c1)=
      ⟨.inr .stay,texHierarchyOrdinaryScanMaterial c1,fun i=>if i=code then .left else .stay⟩:=by
        have q : c1.state=.inl 1:=congrArg (fun x=>x.state) first
        simp [T,texHierarchyPhysicalMotionDecodeTableMaterial,q,texHierarchyOrdinaryScanMaterial,nextEnd]
    have second : step c1=⟨.inr .stay,fun i=>c1.heads i+((if i=code then .left else .stay):TwoTapes.StagedDecoder.Motion).offset,c1.tape⟩:=texHierarchyOrdinaryEchoMoveStepMaterial T c1 (.inr .stay) _ row1
    have actual : out=step c1:=rfl
    rw [actual,second]
    refine ⟨rfl,?_,congrArg (fun x=>x.tape) first,?_⟩
    · funext i
      change c1.heads i+((if i=code then .left else .stay):TwoTapes.StagedDecoder.Motion).offset=c.heads i
      rw [first]
      by_cases eq : i=code <;> simp [eq,TwoTapes.StagedDecoder.Motion.offset]
    · intro t ht m
      have which : t=0∨t=1:=by change t<2 at ht;omega
      rcases which with rfl|rfl
      · change c.state≠.inr m;rw [mode];exact Sum.inl_ne_inr
      · change c1.state≠.inr m;rw [first];exact Sum.inl_ne_inr
  | right=>
    have mark0 : c.tape (code,c.heads code)=some true:=by
      have first:=marks 0 (by decide)
      simpa only [Int.ofNat_eq_natCast,Int.natCast_zero,Int.add_zero] using first
    have mark1 : c.tape (code,c.heads code+1)=some true:=marks 1 (by decide)
    have row0 : T c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨.inl 1,texHierarchyOrdinaryScanMaterial c,fun i=>if i=code then .right else .stay⟩:=by
        simp [T,texHierarchyPhysicalMotionDecodeTableMaterial,mode,texHierarchyOrdinaryScanMaterial,mark0]
    let c1:=step c
    have first : c1=⟨.inl 1,fun i=>c.heads i+((if i=code then .right else .stay):TwoTapes.StagedDecoder.Motion).offset,c.tape⟩:=
      texHierarchyOrdinaryEchoMoveStepMaterial T c (.inl 1) _ row0
    have nextMark : c1.tape (code,c1.heads code)=some true:=by rw [first];simpa [TwoTapes.StagedDecoder.Motion.offset] using mark1
    have row1 : T c1.state (texHierarchyOrdinaryScanMaterial c1)=
      ⟨.inl 2,texHierarchyOrdinaryScanMaterial c1,fun i=>if i=code then .right else .stay⟩:=by
        have q : c1.state=.inl 1:=congrArg (fun x=>x.state) first
        simp [T,texHierarchyPhysicalMotionDecodeTableMaterial,q,texHierarchyOrdinaryScanMaterial,nextMark]
    let c2:=step c1
    have second : c2=⟨.inl 2,fun i=>c1.heads i+((if i=code then .right else .stay):TwoTapes.StagedDecoder.Motion).offset,c1.tape⟩:=
      texHierarchyOrdinaryEchoMoveStepMaterial T c1 (.inl 2) _ row1
    have row2 : T c2.state (texHierarchyOrdinaryScanMaterial c2)=
      ⟨.inl 3,texHierarchyOrdinaryScanMaterial c2,fun i=>if i=code then .left else .stay⟩:=by
        have q : c2.state=.inl 2:=congrArg (fun x=>x.state) second
        simp [T,texHierarchyPhysicalMotionDecodeTableMaterial,q]
    let c3:=step c2
    have third : c3=⟨.inl 3,fun i=>c2.heads i+((if i=code then .left else .stay):TwoTapes.StagedDecoder.Motion).offset,c2.tape⟩:=
      texHierarchyOrdinaryEchoMoveStepMaterial T c2 (.inl 3) _ row2
    have row3 : T c3.state (texHierarchyOrdinaryScanMaterial c3)=
      ⟨.inr .right,texHierarchyOrdinaryScanMaterial c3,fun i=>if i=code then .left else .stay⟩:=by
        have q : c3.state=.inl 3:=congrArg (fun x=>x.state) third
        simp [T,texHierarchyPhysicalMotionDecodeTableMaterial,q]
    have fourth : step c3=⟨.inr .right,fun i=>c3.heads i+((if i=code then .left else .stay):TwoTapes.StagedDecoder.Motion).offset,c3.tape⟩:=texHierarchyOrdinaryEchoMoveStepMaterial T c3 (.inr .right) _ row3
    have actual : out=step c3:=rfl
    rw [actual,fourth]
    refine ⟨rfl,?_,?_,?_⟩
    · funext i
      change c3.heads i+((if i=code then .left else .stay):TwoTapes.StagedDecoder.Motion).offset=c.heads i
      rw [third,second,first]
      by_cases eq : i=code <;> simp [eq,TwoTapes.StagedDecoder.Motion.offset]
    · rw [third,second,first]
    · intro t ht m
      have which : t=0∨t=1∨t=2∨t=3:=by change t<4 at ht;omega
      rcases which with rfl|rfl|rfl|rfl
      · change c.state≠.inr m;rw [mode];exact Sum.inl_ne_inr
      · change c1.state≠.inr m;rw [first];exact Sum.inl_ne_inr
      · change c2.state≠.inr m;rw [second];exact Sum.inl_ne_inr
      · change c3.state≠.inr m;rw [third];exact Sum.inl_ne_inr

end TwoTapes.Physical.Preparation
