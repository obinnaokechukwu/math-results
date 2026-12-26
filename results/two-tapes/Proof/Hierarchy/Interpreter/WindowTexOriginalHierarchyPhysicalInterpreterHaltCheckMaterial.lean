module
public import WindowTexOriginalHierarchyPhysicalInterpreterFrameMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryClockCopyRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- Fixed physical test of the canonical unary state counter:
zero marks means reject (control 2), one means accept (3),
and two or more means live (4). Two real scanned bits suffice,
and the state counter and all heads are restored. -/
def texHierarchyPhysicalInterpreterHaltCheckTableMaterial :
    TexHierarchyOrdinaryTableMaterial 12 (Fin 5) (Option Bool) :=
  fun st xs=>
    if st=0 then
      if xs 1=some true then ⟨1,xs,fun i=>if i=1 then .right else .stay⟩
      else ⟨2,xs,fun _=>.stay⟩
    else if st=1 then
      ⟨if xs 1=some true then 4 else 3,xs,fun i=>if i=1 then .left else .stay⟩
    else ⟨st,xs,fun _=>.stay⟩

def texHierarchyPhysicalInterpreterHaltCheckPaidMaterial (state : Nat) : Nat :=
  if state=0 then 1 else 2

def texHierarchyPhysicalInterpreterHaltCheckResultMaterial (state : Nat) : Fin 5 :=
  if state=0 then 2 else if state=1 then 3 else 4

/-- Exact actual state verdict of a canonical unary state
counter, reached on the fixed two-row physical scanner, with
strict earlier controls 0/1 and complete tape/head custody. -/
theorem texHierarchyPhysicalInterpreterHaltCheckMaterial (state : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 5) (Option Bool)) (mode : c.state=0)
    (chart : TexHierarchyPhysicalUnaryOperandMaterial c 1 (c.heads 1) state):
    let paid:=texHierarchyPhysicalInterpreterHaltCheckPaidMaterial state
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInterpreterHaltCheckTableMaterial) paid c
    out.state=texHierarchyPhysicalInterpreterHaltCheckResultMaterial state ∧ out.heads=c.heads ∧ out.tape=c.tape ∧
    (∀ t<paid,let q:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInterpreterHaltCheckTableMaterial) t c).state
      ; q=0∨q=1) :=by
  intro paid out
  let T:=texHierarchyPhysicalInterpreterHaltCheckTableMaterial
  let step:=texHierarchyOrdinaryStepMaterial T
  by_cases zero : state=0
  · have bit : c.tape (1,c.heads 1)=some false:=by
      have endMark:=chart.2.1
      rw [zero] at endMark
      simpa only [Int.ofNat_eq_natCast,Int.natCast_zero,Int.add_zero] using endMark
    have row : T c.state (texHierarchyOrdinaryScanMaterial c)=
        ⟨2,texHierarchyOrdinaryScanMaterial c,fun _=>.stay⟩:=by simp [T,texHierarchyPhysicalInterpreterHaltCheckTableMaterial,mode,texHierarchyOrdinaryScanMaterial,bit]
    have actual : out=step c:=by
      have date : paid=1:=by simp [paid,texHierarchyPhysicalInterpreterHaltCheckPaidMaterial,zero]
      unfold out
      rw [date]
      rfl
    have finish : step c=⟨2,fun i=>c.heads i+0,c.tape⟩:=texHierarchyOrdinaryEchoMoveStepMaterial T c 2 _ row
    rw [actual,finish]
    refine ⟨?_,funext (fun _=>Int.add_zero _),rfl,?_⟩
    · simp [texHierarchyPhysicalInterpreterHaltCheckResultMaterial,zero]
    · intro t ht
      have date : paid=1:=by simp [paid,texHierarchyPhysicalInterpreterHaltCheckPaidMaterial,zero]
      have at0 : t=0:=by omega
      subst t
      exact Or.inl mode
  · have positive : 0<state:=by omega
    have bit : c.tape (1,c.heads 1)=some true:=by
      have one:=chart.1 0 positive
      simpa only [Int.ofNat_eq_natCast,Int.natCast_zero,Int.add_zero] using one
    have row : T c.state (texHierarchyOrdinaryScanMaterial c)=
        ⟨1,texHierarchyOrdinaryScanMaterial c,fun i=>if i=1 then .right else .stay⟩:=by simp [T,texHierarchyPhysicalInterpreterHaltCheckTableMaterial,mode,texHierarchyOrdinaryScanMaterial,bit]
    let mid:=step c
    have first : mid=⟨1,fun i=>c.heads i+((if i=1 then .right else .stay):TwoTapes.StagedDecoder.Motion).offset,c.tape⟩:=
      texHierarchyOrdinaryEchoMoveStepMaterial T c 1 _ row
    have midMode : mid.state=1:=congrArg (fun y=>y.state) first
    have midHead : mid.heads 1=c.heads 1+1:=by rw [first];change c.heads 1+((if (1:Fin 12)=1 then .right else .stay):TwoTapes.StagedDecoder.Motion).offset=_;rw [ite_eq_left rfl];rfl
    have midTape : mid.tape=c.tape:=congrArg (fun y=>y.tape) first
    have readback : (mid.tape (1,mid.heads 1)=some true)↔state≠1:=by
      rw [midTape,midHead]
      by_cases one : state=1
      · have endMark:=chart.2.1
        rw [one] at endMark
        change c.tape (1,c.heads 1+1)=some false at endMark
        simp [endMark,one]
      · have inside : 1<state:=by omega
        have mark:=chart.1 1 inside
        change c.tape (1,c.heads 1+1)=some true at mark
        simp [mark,one]
    have row1 : T mid.state (texHierarchyOrdinaryScanMaterial mid)=
      ⟨texHierarchyPhysicalInterpreterHaltCheckResultMaterial state,texHierarchyOrdinaryScanMaterial mid,fun i=>if i=1 then .left else .stay⟩:=by
      by_cases one : state=1
      · have notTrue : mid.tape (1,mid.heads 1)≠some true:=fun h=>(readback.mp h) one
        simp [T,texHierarchyPhysicalInterpreterHaltCheckTableMaterial,midMode,texHierarchyOrdinaryScanMaterial,notTrue,
          texHierarchyPhysicalInterpreterHaltCheckResultMaterial,one]
      · have trueMark : mid.tape (1,mid.heads 1)=some true:=readback.mpr one
        simp [T,texHierarchyPhysicalInterpreterHaltCheckTableMaterial,midMode,texHierarchyOrdinaryScanMaterial,trueMark,
          texHierarchyPhysicalInterpreterHaltCheckResultMaterial,zero,one]
    have actual : out=step mid:=by
      have date : paid=2:=by simp [paid,texHierarchyPhysicalInterpreterHaltCheckPaidMaterial,zero]
      unfold out
      rw [date]
      rfl
    have finish : step mid=⟨texHierarchyPhysicalInterpreterHaltCheckResultMaterial state,
      fun i=>mid.heads i+((if i=1 then .left else .stay):TwoTapes.StagedDecoder.Motion).offset,mid.tape⟩:=
      texHierarchyOrdinaryEchoMoveStepMaterial T mid _ _ row1
    rw [actual,finish]
    refine ⟨rfl,?_,midTape,?_⟩
    · funext i
      change mid.heads i+((if i=1 then .left else .stay):TwoTapes.StagedDecoder.Motion).offset=c.heads i
      rw [first]
      by_cases here : i=1 <;> simp [here,TwoTapes.StagedDecoder.Motion.offset]
    · intro t ht
      have date : paid=2:=by simp [paid,texHierarchyPhysicalInterpreterHaltCheckPaidMaterial,zero]
      have which : t=0∨t=1:=by omega
      rcases which with rfl|rfl
      · exact Or.inl mode
      · exact Or.inr midMode

end TwoTapes.Physical.Preparation
