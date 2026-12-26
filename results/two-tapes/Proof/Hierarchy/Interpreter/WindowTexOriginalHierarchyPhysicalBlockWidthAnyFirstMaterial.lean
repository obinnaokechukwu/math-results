module
public import WindowTexOriginalHierarchyPhysicalBlockWidthMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

theorem texHierarchyPhysicalBlockWidthAnyFirstMaterial {p : Nat} (width work : Fin p) (_apart : width≠work)
    (m : TwoTapes.StagedDecoder.Motion) (n : Nat) (c : TexHierarchyOrdinaryConfigurationMaterial p (TwoTapes.StagedDecoder.Motion×Fin 3) (Option Bool))
    (mode : c.state=(m,0))
    (marks : ∀ i<n,c.tape (width,c.heads width+Int.ofNat i)=some true)
    (delimiter : c.tape (width,c.heads width+Int.ofNat n)=some false)
    (_sentinel : c.tape (width,c.heads width-1)=none) :
    ∀ t<2*n+2,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalBlockWidthTableMaterial width work)) t c).state.2≠2 :=by
  intro t ht impossible
  let T:=texHierarchyPhysicalBlockWidthTableMaterial width work
  let step:=texHierarchyOrdinaryStepMaterial T
  let mid:=texHierarchyPrimitiveRunMaterial step n c
  obtain ⟨prior,heads,echo⟩:=texHierarchyPhysicalBlockWidthForwardMaterial width work m n c mode marks
  have atWidth : mid.heads width=c.heads width+Int.ofNat n:=by rw [heads];simp [TwoTapes.StagedDecoder.Motion.offset]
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
  by_cases left : t≤n
  · have priorState:=(texHierarchyPhysicalBlockWidthForwardMaterial width work m t c mode
      (fun i hi=>marks i (Nat.lt_of_lt_of_le hi left))).1
    exact (by decide : (0:Fin 3)≠2) ((congrArg Prod.snd priorState).symm.trans impossible)
  · let j:=t-(n+1)
    have date : t=n+1+j:=by dsimp [j];omega
    have range : j≤n:=by dsimp [j];omega
    have runStart : texHierarchyPrimitiveRunMaterial step (n+1) c=start:=texHierarchyPrimitiveRunLastStepMaterial step n c
    have actualPrefix : texHierarchyPrimitiveRunMaterial step t c=texHierarchyPrimitiveRunMaterial step j start:=by
      rw [date,texHierarchyPrimitiveRunAppendMaterial,runStart]
    have priorState:=(texHierarchyPhysicalBlockWidthBackwardMaterial width work m j start startMode
      (fun i hi=>reverse i (Nat.lt_of_lt_of_le hi range))).1
    change (texHierarchyPrimitiveRunMaterial step t c).state.2=2 at impossible
    rw [actualPrefix] at impossible
    exact (by decide : (1:Fin 3)≠2) ((congrArg Prod.snd priorState).symm.trans impossible)

end TwoTapes.Physical.Preparation
