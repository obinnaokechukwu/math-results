module
public import WindowTexOriginalHierarchyPhysicalUnaryHeaderMeasuredMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryClockCopyRowsMaterial
public import WindowTexOriginalHierarchyPhysicalLambdaFrameMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

def texHierarchyPhysicalDescriptionMinimumWidthTableMaterial :
    TexHierarchyOrdinaryTableMaterial 2 (Fin 8) (Option Bool):=
  fun q xs=>
    if h:q.val<3 then
      if xs 1=some true then ⟨⟨q.val+1,by omega⟩,xs,fun i=>if i=1 then .right else .stay⟩
      else ⟨7,xs,fun _=>.stay⟩
    else if h:q.val<6 then ⟨⟨q.val+1,by omega⟩,xs,fun i=>if i=1 then .left else .stay⟩
    else ⟨q,xs,fun _=>.stay⟩

/-- Actual minimum width check, needed because canonical input
codes 0/1/2 must each fit a block. This six-tick check reads
the first three true width marks and restores the real head. -/
theorem texHierarchyPhysicalDescriptionMinimumWidthMaterial (a : Nat) (room : 3≤a)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 8) (Option Bool)) (entry : c.state=0)
    (width : TexHierarchyPhysicalUnaryOperandMaterial c 1 (c.heads 1) a):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionMinimumWidthTableMaterial) 6 c
    out.state=6 ∧ out.heads=c.heads ∧ out.tape=c.tape ∧
    (∀ t<6,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionMinimumWidthTableMaterial) t c).state≠6):=by
  intro out
  let T:=texHierarchyPhysicalDescriptionMinimumWidthTableMaterial
  let step:=texHierarchyOrdinaryStepMaterial T
  have forward : ∀ n≤3,
    let y:=texHierarchyPrimitiveRunMaterial step n c
    y.state.val=n ∧ y.heads 0=c.heads 0 ∧ y.heads 1=c.heads 1+Int.ofNat n ∧ y.tape=c.tape:=by
    intro n
    induction n with
    | zero=>
      intro hn y
      exact ⟨congrArg Fin.val entry,rfl,(Int.add_zero _).symm,rfl⟩
    | succ n ih=>
      intro hn y
      let prior:=texHierarchyPrimitiveRunMaterial step n c
      obtain ⟨mode,h0,h1,echo⟩:=ih (by omega)
      have bit : prior.tape (1,prior.heads 1)=some true:=by rw [h1,echo];exact width.1 n (by omega)
      have low : prior.state.val<3:=by rw [mode];omega
      have row : T prior.state (texHierarchyOrdinaryScanMaterial prior)=
        ⟨⟨prior.state.val+1,by omega⟩,texHierarchyOrdinaryScanMaterial prior,fun i=>if i=1 then .right else .stay⟩:=by
        simp [T,texHierarchyPhysicalDescriptionMinimumWidthTableMaterial,low,texHierarchyOrdinaryScanMaterial,bit]
      have actual : y=step prior:=texHierarchyPrimitiveRunLastStepMaterial step n c
      have edge : step prior=⟨⟨prior.state.val+1,by omega⟩,fun i=>prior.heads i+((if i=1 then .right else .stay):TwoTapes.StagedDecoder.Motion).offset,prior.tape⟩:=
        texHierarchyOrdinaryEchoMoveStepMaterial T prior _ _ row
      rw [actual,edge]
      refine ⟨congrArg (·+1) mode,?_,?_,echo⟩
      · change prior.heads 0+0=_;rw [Int.add_zero];exact h0
      · change prior.heads 1+1=c.heads 1+Int.ofNat (n+1)
        rw [h1];simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one];omega
  let mid:=texHierarchyPrimitiveRunMaterial step 3 c
  obtain ⟨mode,h0,h1,echo⟩:=forward 3 (by omega)
  have backward : ∀ n≤3,
    let y:=texHierarchyPrimitiveRunMaterial step n mid
    y.state.val=3+n ∧ y.heads 0=mid.heads 0 ∧ y.heads 1=mid.heads 1-Int.ofNat n ∧ y.tape=mid.tape:=by
    intro n
    induction n with
    | zero=>intro hn y;exact ⟨mode,rfl,(Int.sub_zero _).symm,rfl⟩
    | succ n ih=>
      intro hn y
      let prior:=texHierarchyPrimitiveRunMaterial step n mid
      obtain ⟨st,p0,p1,tape⟩:=ih (by omega)
      have notLow : ¬prior.state.val<3:=by rw [st];omega
      have low : prior.state.val<6:=by rw [st];omega
      have row : T prior.state (texHierarchyOrdinaryScanMaterial prior)=
        ⟨⟨prior.state.val+1,by omega⟩,texHierarchyOrdinaryScanMaterial prior,fun i=>if i=1 then .left else .stay⟩:=by
        simp [T,texHierarchyPhysicalDescriptionMinimumWidthTableMaterial,notLow,low]
      have actual : y=step prior:=texHierarchyPrimitiveRunLastStepMaterial step n mid
      have edge : step prior=⟨⟨prior.state.val+1,by omega⟩,fun i=>prior.heads i+((if i=1 then .left else .stay):TwoTapes.StagedDecoder.Motion).offset,prior.tape⟩:=
        texHierarchyOrdinaryEchoMoveStepMaterial T prior _ _ row
      rw [actual,edge]
      refine ⟨?_,?_,?_,tape⟩
      · change prior.state.val+1=3+(n+1);rw [st];omega
      · change prior.heads 0+0=_;rw [Int.add_zero];exact p0
      · change prior.heads 1-1=mid.heads 1-Int.ofNat (n+1)
        rw [p1];simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one];omega
  obtain ⟨term,z0,z1,held⟩:=backward 3 (by omega)
  have actual : out=texHierarchyPrimitiveRunMaterial step 3 mid:=texHierarchyPrimitiveRunAppendMaterial step 3 3 c
  refine ⟨?_,?_,?_,?_⟩
  · rw [actual];exact Fin.ext term
  · rw [actual]
    funext i
    have values : ∀ j:Fin 2,j=0∨j=1:=by decide
    rcases values i with rfl|rfl
    · exact z0.trans h0
    · rw [z1,h1];omega
  · rw [actual];exact held.trans echo
  · intro t ht bad
    by_cases before : t≤3
    · have old:=(forward t before).1
      have wrong : (texHierarchyPrimitiveRunMaterial step t c).state.val=6:=congrArg Fin.val bad
      rw [old] at wrong
      omega
    · let j:=t-3
      have date : t=3+j:=by dsimp [j];omega
      have small : j≤3:=by dsimp [j];omega
      have old:=(backward j small).1
      have same : texHierarchyPrimitiveRunMaterial step t c=texHierarchyPrimitiveRunMaterial step j mid:=by rw [date,texHierarchyPrimitiveRunAppendMaterial]
      rw [same] at bad
      have wrong : (texHierarchyPrimitiveRunMaterial step j mid).state.val=6:=congrArg Fin.val bad
      rw [old] at wrong
      omega

end TwoTapes.Physical.Preparation
