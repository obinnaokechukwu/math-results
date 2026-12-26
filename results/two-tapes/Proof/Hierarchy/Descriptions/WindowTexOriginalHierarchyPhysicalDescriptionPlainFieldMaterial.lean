module
public import WindowTexOriginalHierarchyPhysicalUnaryHeaderMeasuredMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryClockCopyRowsMaterial
public import WindowTexOriginalHierarchyOrdinaryVirtualScheduleMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- For a state identifier, read its complete finite unary field.
For a motion, the ordinary control admits only lengths 0,1,2.
Both require the real zero delimiter, and truncation rejects. -/
def texHierarchyPhysicalDescriptionPlainFieldTableMaterial (motion : Bool):
    TexHierarchyOrdinaryTableMaterial 2 (Fin 5) (Option Bool):=
  fun q xs=>
    if q.val<3 then
      if xs 0=some false then ⟨3,xs,fun i=>if i=0 then .right else .stay⟩
      else if xs 0=some true then
        if motion then
          if h:q.val<2 then ⟨⟨q.val+1,by omega⟩,xs,fun i=>if i=0 then .right else .stay⟩
          else ⟨4,xs,fun _=>.stay⟩
        else ⟨0,xs,fun i=>if i=0 then .right else .stay⟩
      else ⟨4,xs,fun _=>.stay⟩
    else ⟨q,xs,fun _=>.stay⟩

theorem texHierarchyPhysicalDescriptionPlainFieldForwardMaterial (motion : Bool) (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 5) (Option Bool)) (entry : c.state.val<3)
    (room : motion=true → c.state.val+n≤2) (marks : ∀ i<n,c.tape (0,c.heads 0+Int.ofNat i)=some true):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalDescriptionPlainFieldTableMaterial motion)) n c
    out.state.val<3 ∧ (motion=true → out.state.val=c.state.val+n) ∧
    out.heads 0=c.heads 0+Int.ofNat n ∧ out.heads 1=c.heads 1 ∧ out.tape=c.tape:=by
  induction n generalizing c with
  | zero=>exact ⟨entry,fun _=>(Nat.add_zero _).symm,(Int.add_zero _).symm,rfl,rfl⟩
  | succ n ih=>
    intro out
    let T:=texHierarchyPhysicalDescriptionPlainFieldTableMaterial motion
    let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) n c
    obtain ⟨live,count,h0,h1,echo⟩:=ih c entry (fun h=>by have good:=room h;omega) (fun i hi=>marks i (by omega))
    have read : mid.tape (0,mid.heads 0)=some true:=by rw [h0,echo];exact marks n (by omega)
    let next : Fin 5:=if m:motion=true then ⟨mid.state.val+1,by have eq : mid.state.val=c.state.val+n:=count m;have r:=room m;omega⟩ else 0
    have nextLow : next.val<3:=by
      dsimp [next]
      by_cases m : motion=true
      · rw [dite_eq_left m]
        change mid.state.val+1<3
        have eq : mid.state.val=c.state.val+n:=count m
        have good:=room m;omega
      · rw [dite_eq_right m];decide
    have nextCount : motion=true → next.val=c.state.val+(n+1):=by
      intro m;dsimp [next];rw [dite_eq_left m];change mid.state.val+1=c.state.val+(n+1);rw [count m];omega
    have row : T mid.state (texHierarchyOrdinaryScanMaterial mid)=
        ⟨next,texHierarchyOrdinaryScanMaterial mid,fun i=>if i=0 then .right else .stay⟩:=by
      have headTrue : texHierarchyOrdinaryScanMaterial mid 0=some true:=read
      have notFalse : texHierarchyOrdinaryScanMaterial mid 0≠some false:=by rw [headTrue];decide
      have small : motion=true → mid.state.val<2:=by
        intro m
        have eq : mid.state.val=c.state.val+n:=count m
        have bound:=room m;omega
      unfold T texHierarchyPhysicalDescriptionPlainFieldTableMaterial
      rw [ite_eq_left live,ite_eq_right notFalse,ite_eq_left headTrue]
      by_cases m : motion=true
      · rw [ite_eq_left m,dite_eq_left (small m)]
        change (⟨⟨mid.state.val+1,_⟩,_,_⟩:TexHierarchyOrdinaryInstructionMaterial 2 (Fin 5) (Option Bool))=_
        dsimp [next];rw [dite_eq_left m]
      · rw [ite_eq_right m];dsimp [next];rw [dite_eq_right m]
    have actual : out=texHierarchyOrdinaryStepMaterial T mid:=texHierarchyPrimitiveRunLastStepMaterial _ n c
    have edge:=texHierarchyOrdinaryEchoMoveStepMaterial T mid _ _ row
    rw [actual,edge]
    refine ⟨nextLow,nextCount,?_,?_,echo⟩
    · change mid.heads 0+1=c.heads 0+Int.ofNat (n+1)
      rw [h0];simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one];omega
    · change mid.heads 1+0=c.heads 1;rw [Int.add_zero];exact h1

theorem texHierarchyPhysicalDescriptionPlainFieldMaterial (motion : Bool) (v : Nat)
    (room : motion=true → v≤2)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 5) (Option Bool)) (entry : c.state=0)
    (marks : ∀ i<v,c.tape (0,c.heads 0+Int.ofNat i)=some true)
    (delimiter : c.tape (0,c.heads 0+Int.ofNat v)=some false):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalDescriptionPlainFieldTableMaterial motion)) (v+1) c
    out.state=3 ∧ out.heads 0=c.heads 0+Int.ofNat v+1 ∧ out.heads 1=c.heads 1 ∧ out.tape=c.tape ∧
    (∀ t<v+1,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalDescriptionPlainFieldTableMaterial motion)) t c).state≠3):=by
  intro out
  let T:=texHierarchyPhysicalDescriptionPlainFieldTableMaterial motion
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) v c
  have zero : c.state.val=0:=congrArg Fin.val entry
  obtain ⟨live,_count,h0,h1,echo⟩:=texHierarchyPhysicalDescriptionPlainFieldForwardMaterial motion v c
    (by rw [zero];omega) (fun m=>by rw [zero,Nat.zero_add];exact room m) marks
  have read : mid.tape (0,mid.heads 0)=some false:=by rw [h0,echo];exact delimiter
  have row : T mid.state (texHierarchyOrdinaryScanMaterial mid)=
      ⟨3,texHierarchyOrdinaryScanMaterial mid,fun i=>if i=0 then .right else .stay⟩:=by
    have active : mid.state.val<3:=live
    simp [T,texHierarchyPhysicalDescriptionPlainFieldTableMaterial,active,texHierarchyOrdinaryScanMaterial,read]
  have actual : out=texHierarchyOrdinaryStepMaterial T mid:=texHierarchyPrimitiveRunLastStepMaterial _ v c
  have edge:=texHierarchyOrdinaryEchoMoveStepMaterial T mid _ _ row
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [actual,edge]
  · rw [actual,edge];change mid.heads 0+1=_;rw [h0]
  · rw [actual,edge];change mid.heads 1+0=_;rw [Int.add_zero];exact h1
  · rw [actual,edge];exact echo
  · intro t ht bad
    have prior:=(texHierarchyPhysicalDescriptionPlainFieldForwardMaterial motion t c (by rw [zero];omega)
      (fun m=>by have bound:=room m;rw [zero];omega)
      (fun i hi=>marks i (by omega))).1
    have wrong:=congrArg Fin.val bad
    change _=3 at wrong
    omega

end TwoTapes.Physical.Preparation
