module
public import WindowTexOriginalHierarchyPhysicalBlockMotionRowsMaterial
public import WindowTexOriginalHierarchyOrdinaryVirtualScheduleMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryHeaderMeasuredMaterial
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

theorem texHierarchyPhysicalBlockWidthForwardMaterial {p : Nat} (width work : Fin p) (m : TwoTapes.StagedDecoder.Motion)
    (n : Nat) (c : TexHierarchyOrdinaryConfigurationMaterial p (TwoTapes.StagedDecoder.Motion×Fin 3) (Option Bool))
    (mode : c.state=(m,0))
    (marks : ∀ i<n,c.tape (width,c.heads width+Int.ofNat i)=some true) :
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalBlockWidthTableMaterial width work)) n c
    out.state=(m,0) ∧
    (∀ i,out.heads i=c.heads i+Int.ofNat n*((if i=width then .right else if i=work then m else .stay):TwoTapes.StagedDecoder.Motion).offset) ∧ out.tape=c.tape :=by
  induction n generalizing c with
  | zero=>
    intro out
    refine ⟨mode,?_,rfl⟩
    intro i
    change c.heads i=c.heads i+Int.ofNat 0*_
    simp
  | succ n ih=>
    intro out
    let T:=texHierarchyPhysicalBlockWidthTableMaterial width work
    let before:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) n c
    obtain ⟨prior,heads,echo⟩:=ih c mode (fun i hi=>marks i (by omega))
    have atWidth : before.heads width=c.heads width+Int.ofNat n:=by
      rw [heads]
      simp [TwoTapes.StagedDecoder.Motion.offset]
    have last : before.tape (width,before.heads width)=some true:=by rw [echo,atWidth];exact marks n (by omega)
    have actual : out=texHierarchyOrdinaryStepMaterial T before:=texHierarchyPrimitiveRunLastStepMaterial _ n c
    have row:=texHierarchyPhysicalBlockWidthAdvanceRowMaterial width work m before prior last
    rw [actual,row]
    refine ⟨rfl,?_,echo⟩
    intro i
    change before.heads i+((if i=width then .right else if i=work then m else .stay):TwoTapes.StagedDecoder.Motion).offset=
      c.heads i+Int.ofNat (n+1)*((if i=width then .right else if i=work then m else .stay):TwoTapes.StagedDecoder.Motion).offset
    rw [heads]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
    ring

theorem texHierarchyPhysicalBlockWidthBackwardMaterial {p : Nat} (width work : Fin p) (m : TwoTapes.StagedDecoder.Motion)
    (n : Nat) (c : TexHierarchyOrdinaryConfigurationMaterial p (TwoTapes.StagedDecoder.Motion×Fin 3) (Option Bool))
    (mode : c.state=(m,1))
    (marks : ∀ i<n,c.tape (width,c.heads width-Int.ofNat i)=some true) :
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalBlockWidthTableMaterial width work)) n c
    out.state=(m,1) ∧
    (∀ i,out.heads i=if i=width then c.heads i-Int.ofNat n else c.heads i) ∧ out.tape=c.tape :=by
  induction n generalizing c with
  | zero=>
    intro out
    refine ⟨mode,?_,rfl⟩
    intro i
    change c.heads i=if i=width then c.heads i-Int.ofNat 0 else c.heads i
    by_cases h : i=width <;> simp [h]
  | succ n ih=>
    intro out
    let T:=texHierarchyPhysicalBlockWidthTableMaterial width work
    let before:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) n c
    obtain ⟨prior,heads,echo⟩:=ih c mode (fun i hi=>marks i (by omega))
    have atWidth : before.heads width=c.heads width-Int.ofNat n:=by rw [heads,ite_eq_left rfl]
    have last : before.tape (width,before.heads width)=some true:=by rw [echo,atWidth];exact marks n (by omega)
    have actual : out=texHierarchyOrdinaryStepMaterial T before:=texHierarchyPrimitiveRunLastStepMaterial _ n c
    have row:=texHierarchyPhysicalBlockWidthRewindRowMaterial width work m before prior last
    rw [actual,row]
    refine ⟨rfl,?_,echo⟩
    intro i
    change before.heads i+((if i=width then .left else .stay):TwoTapes.StagedDecoder.Motion).offset=
      if i=width then c.heads i-Int.ofNat (n+1) else c.heads i
    rw [heads]
    by_cases eq : i=width
    · rw [ite_eq_left eq,ite_eq_left eq,ite_eq_left eq]
      change c.heads i-Int.ofNat n+(-1)=c.heads i-Int.ofNat (n+1)
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
      omega
    · rw [ite_eq_right eq,ite_eq_right eq,ite_eq_right eq]
      exact Int.add_zero _

/-- A real two-way fixed-width work-head move. The fixed static
row uses only the decoded finite motion and scanned unary width;
the actual measured run shifts the work head by n times that
motion and restores the unchanged width template. All tapes
are read-only and every unrelated head is parked. -/
theorem texHierarchyPhysicalBlockWidthMeasuredMaterial {p : Nat} (width work : Fin p) (apart : width≠work)
    (m : TwoTapes.StagedDecoder.Motion) (n : Nat) (c : TexHierarchyOrdinaryConfigurationMaterial p (TwoTapes.StagedDecoder.Motion×Fin 3) (Option Bool))
    (mode : c.state=(m,0))
    (marks : ∀ i<n,c.tape (width,c.heads width+Int.ofNat i)=some true)
    (delimiter : c.tape (width,c.heads width+Int.ofNat n)=some false)
    (sentinel : c.tape (width,c.heads width-1)=none) :
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalBlockWidthTableMaterial width work)) (2*n+2) c
    out.state=(m,2) ∧ out.heads width=c.heads width ∧
    out.heads work=c.heads work+Int.ofNat n*m.offset ∧
    (∀ i,i≠width → i≠work → out.heads i=c.heads i) ∧ out.tape=c.tape ∧
    (∀ t<2*n+2,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalBlockWidthTableMaterial width work)) t c).state≠(m,2)) :=by
  intro out
  let T:=texHierarchyPhysicalBlockWidthTableMaterial width work
  let step:=texHierarchyOrdinaryStepMaterial T
  let mid:=texHierarchyPrimitiveRunMaterial step n c
  obtain ⟨prior,heads,echo⟩:=texHierarchyPhysicalBlockWidthForwardMaterial width work m n c mode marks
  have atWidth : mid.heads width=c.heads width+Int.ofNat n:=by rw [heads];simp [TwoTapes.StagedDecoder.Motion.offset]
  have atWork : mid.heads work=c.heads work+Int.ofNat n*m.offset:=by rw [heads];simp [Ne.symm apart]
  have endRead : mid.tape (width,mid.heads width)=some false:=by rw [echo,atWidth];exact delimiter
  let start:=step mid
  have launch : start=⟨(m,1),fun i=>mid.heads i+((if i=width then .left else .stay):TwoTapes.StagedDecoder.Motion).offset,mid.tape⟩:=
    texHierarchyPhysicalBlockWidthDelimiterRowMaterial width work m mid prior endRead
  have startMode : start.state=(m,1):=congrArg (fun x=>x.state) launch
  have startHead : start.heads width=c.heads width+Int.ofNat n-1:=by
    rw [launch]
    change mid.heads width+((if width=width then .left else .stay):TwoTapes.StagedDecoder.Motion).offset=_
    rw [ite_eq_left rfl,atWidth];rfl
  have startEcho : start.tape=mid.tape:=congrArg (fun x=>x.tape) launch
  have reverse : ∀ i<n,start.tape (width,start.heads width-Int.ofNat i)=some true:=by
    intro i hi
    let j:=n-1-i
    have jn : j<n:=by dsimp [j];omega
    have addr : c.heads width+Int.ofNat n-1-Int.ofNat i=c.heads width+Int.ofNat j:=by dsimp [j];omega
    rw [startEcho,echo,startHead,addr]
    exact marks j jn
  let before:=texHierarchyPrimitiveRunMaterial step n start
  obtain ⟨beforeMode,backHeads,backEcho⟩:=texHierarchyPhysicalBlockWidthBackwardMaterial width work m n start startMode reverse
  have beforeWidth : before.heads width=c.heads width-1:=by
    rw [backHeads,ite_eq_left rfl,startHead]
    simp only [Int.ofNat_eq_natCast]
    omega
  have beforeSentinel : before.tape (width,before.heads width)=none:=by rw [backEcho,startEcho,echo,beforeWidth];exact sentinel
  have finish : step before=⟨(m,2),fun i=>before.heads i+((if i=width then .right else .stay):TwoTapes.StagedDecoder.Motion).offset,before.tape⟩:=
    texHierarchyPhysicalBlockWidthHomeRowMaterial width work m before beforeMode beforeSentinel
  have actual : out=step before:=by
    have count : 2*n+2=(n+1)+(n+1):=by omega
    have startRun : texHierarchyPrimitiveRunMaterial step (n+1) c=start:=texHierarchyPrimitiveRunLastStepMaterial step n c
    unfold out
    rw [count,texHierarchyPrimitiveRunAppendMaterial step (n+1) (n+1),startRun]
    exact texHierarchyPrimitiveRunLastStepMaterial step n start
  rw [actual,finish]
  refine ⟨rfl,?_,?_,?_,backEcho.trans (startEcho.trans echo),?_⟩
  · change before.heads width+((if width=width then .right else .stay):TwoTapes.StagedDecoder.Motion).offset=c.heads width
    rw [ite_eq_left rfl,beforeWidth]
    change c.heads width-1+1=c.heads width
    omega
  · change before.heads work+((if work=width then .right else .stay):TwoTapes.StagedDecoder.Motion).offset=_
    rw [backHeads,ite_eq_right (Ne.symm apart),ite_eq_right (Ne.symm apart),launch]
    change mid.heads work+((if work=width then .left else .stay):TwoTapes.StagedDecoder.Motion).offset+0=_
    rw [ite_eq_right (Ne.symm apart),atWork]
    simp [TwoTapes.StagedDecoder.Motion.offset]
  · intro i otherWidth otherWork
    change before.heads i+((if i=width then .right else .stay):TwoTapes.StagedDecoder.Motion).offset=c.heads i
    rw [backHeads,ite_eq_right otherWidth,ite_eq_right otherWidth,launch]
    change mid.heads i+((if i=width then .left else .stay):TwoTapes.StagedDecoder.Motion).offset+0=c.heads i
    rw [ite_eq_right otherWidth,heads,ite_eq_right otherWidth,ite_eq_right otherWork]
    simp [TwoTapes.StagedDecoder.Motion.offset]
  · intro t ht impossible
    by_cases left : t≤n
    · have priorState:=(texHierarchyPhysicalBlockWidthForwardMaterial width work m t c mode
        (fun i hi=>marks i (Nat.lt_of_lt_of_le hi left))).1
      have neq : (0:Fin 3)≠2:=by decide
      exact neq (congrArg Prod.snd (priorState.symm.trans impossible))
    · let j:=t-(n+1)
      have date : t=n+1+j:=by dsimp [j];omega
      have range : j≤n:=by dsimp [j];omega
      have runStart : texHierarchyPrimitiveRunMaterial step (n+1) c=start:=texHierarchyPrimitiveRunLastStepMaterial step n c
      have actualPrefix : texHierarchyPrimitiveRunMaterial step t c=texHierarchyPrimitiveRunMaterial step j start:=by
        rw [date,texHierarchyPrimitiveRunAppendMaterial,runStart]
      have priorState:=(texHierarchyPhysicalBlockWidthBackwardMaterial width work m j start startMode
        (fun i hi=>reverse i (Nat.lt_of_lt_of_le hi range))).1
      change (texHierarchyPrimitiveRunMaterial step t c).state=(m,2) at impossible
      rw [actualPrefix] at impossible
      exact (by decide : (1:Fin 3)≠2) (congrArg Prod.snd (priorState.symm.trans impossible))

end TwoTapes.Physical.Preparation
