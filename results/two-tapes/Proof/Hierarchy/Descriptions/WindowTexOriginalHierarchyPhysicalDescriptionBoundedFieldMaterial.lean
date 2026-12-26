module
public import WindowTexOriginalHierarchyPhysicalUnaryHeaderMeasuredMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryClockCopyRowsMaterial
public import WindowTexOriginalHierarchyPhysicalLambdaFrameMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- A literal unary field is strictly less than the actual
width ruler. Every field mark moves both heads right; the
field delimiter is accepted only while a width mark remains.
The width head returns to its actual blank sentinel and then
origin. Truncated or oversized field rejects. -/
def texHierarchyPhysicalDescriptionBoundedFieldTableMaterial :
    TexHierarchyOrdinaryTableMaterial 2 (Fin 4) (Option Bool):=
  fun q xs=>
    if q=0 then
      if xs 1=some true then
        if xs 0=some true then ⟨0,xs,fun _=>.right⟩
        else if xs 0=some false then ⟨1,xs,fun i=>if i=0 then .right else .left⟩
        else ⟨3,xs,fun _=>.stay⟩
      else ⟨3,xs,fun _=>.stay⟩
    else if q=1 then
      if xs 1=some true then ⟨1,xs,fun i=>if i=1 then .left else .stay⟩
      else if xs 1=none then ⟨2,xs,fun i=>if i=1 then .right else .stay⟩
      else ⟨3,xs,fun _=>.stay⟩
    else ⟨q,xs,fun _=>.stay⟩

theorem texHierarchyPhysicalDescriptionBoundedFieldForwardMaterial (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 4) (Option Bool)) (entry : c.state=0)
    (a : ∀ i<n,c.tape (0,c.heads 0+Int.ofNat i)=some true)
    (b : ∀ i<n,c.tape (1,c.heads 1+Int.ofNat i)=some true):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionBoundedFieldTableMaterial) n c
    out.state=0 ∧ (∀ i,out.heads i=c.heads i+Int.ofNat n) ∧ out.tape=c.tape:=by
  induction n generalizing c with
  | zero=>exact ⟨entry,fun _=>(Int.add_zero _).symm,rfl⟩
  | succ n ih=>
    intro out
    let T:=texHierarchyPhysicalDescriptionBoundedFieldTableMaterial
    let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) n c
    obtain ⟨mode,head,echo⟩:=ih c entry (fun i hi=>a i (by omega)) (fun i hi=>b i (by omega))
    have read0 : mid.tape (0,mid.heads 0)=some true:=by rw [head,echo];exact a n (by omega)
    have read1 : mid.tape (1,mid.heads 1)=some true:=by rw [head,echo];exact b n (by omega)
    have row : T mid.state (texHierarchyOrdinaryScanMaterial mid)=
        ⟨0,texHierarchyOrdinaryScanMaterial mid,fun _=>.right⟩:=by
      rw [mode];simp [T,texHierarchyPhysicalDescriptionBoundedFieldTableMaterial,texHierarchyOrdinaryScanMaterial,read0,read1]
    have edge:=texHierarchyOrdinaryEchoMoveStepMaterial T mid _ _ row
    have actual : out=texHierarchyOrdinaryStepMaterial T mid:=texHierarchyPrimitiveRunLastStepMaterial _ n c
    rw [actual,edge]
    refine ⟨rfl,?_,echo⟩
    intro i
    change mid.heads i+1=c.heads i+Int.ofNat (n+1)
    rw [head]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
    omega

theorem texHierarchyPhysicalDescriptionBoundedFieldReverseMaterial (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 4) (Option Bool)) (entry : c.state=1)
    (marks : ∀ i<n,c.tape (1,c.heads 1-Int.ofNat i)=some true):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionBoundedFieldTableMaterial) n c
    out.state=1 ∧ out.heads 0=c.heads 0 ∧ out.heads 1=c.heads 1-Int.ofNat n ∧ out.tape=c.tape:=by
  induction n generalizing c with
  | zero=>exact ⟨entry,rfl,(Int.sub_zero _).symm,rfl⟩
  | succ n ih=>
    intro out
    let T:=texHierarchyPhysicalDescriptionBoundedFieldTableMaterial
    let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) n c
    obtain ⟨mode,h0,h1,echo⟩:=ih c entry (fun i hi=>marks i (by omega))
    have read : mid.tape (1,mid.heads 1)=some true:=by rw [h1,echo];exact marks n (by omega)
    have row : T mid.state (texHierarchyOrdinaryScanMaterial mid)=
      ⟨1,texHierarchyOrdinaryScanMaterial mid,fun i=>if i=1 then .left else .stay⟩:=by
      rw [mode];simp [T,texHierarchyPhysicalDescriptionBoundedFieldTableMaterial,texHierarchyOrdinaryScanMaterial,read]
    have edge:=texHierarchyOrdinaryEchoMoveStepMaterial T mid _ _ row
    have actual : out=texHierarchyOrdinaryStepMaterial T mid:=texHierarchyPrimitiveRunLastStepMaterial _ n c
    rw [actual,edge]
    refine ⟨rfl,?_,?_,echo⟩
    · change mid.heads 0+0=c.heads 0;rw [Int.add_zero];exact h0
    · change mid.heads 1-1=c.heads 1-Int.ofNat (n+1)
      rw [h1]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
      omega

/-- Actual successful strict width check and paid return.
Both tapes stay bytewise equal, the description advances to
the next real field, and the first successful control hit
occurs after exactly 2v+2 physical instructions. -/
theorem texHierarchyPhysicalDescriptionBoundedFieldMaterial (a v : Nat) (valid : v<a)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 4) (Option Bool))
    (entry : c.state=0)
    (marks : ∀ i<v,c.tape (0,c.heads 0+Int.ofNat i)=some true)
    (delimiter : c.tape (0,c.heads 0+Int.ofNat v)=some false)
    (width : TexHierarchyPhysicalUnaryOperandMaterial c 1 (c.heads 1) a):
    let paid:=2*v+2
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionBoundedFieldTableMaterial) paid c
    out.state=2 ∧ out.heads 0=c.heads 0+Int.ofNat v+1 ∧ out.heads 1=c.heads 1 ∧ out.tape=c.tape ∧
    (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionBoundedFieldTableMaterial) t c).state≠2):=by
  intro paid out
  let T:=texHierarchyPhysicalDescriptionBoundedFieldTableMaterial
  let step:=texHierarchyOrdinaryStepMaterial T
  let mid:=texHierarchyPrimitiveRunMaterial step v c
  obtain ⟨mode,heads,echo⟩:=texHierarchyPhysicalDescriptionBoundedFieldForwardMaterial v c entry marks
    (fun i hi=>width.1 i (Nat.lt_trans hi valid))
  have end0 : mid.tape (0,mid.heads 0)=some false:=by rw [heads,echo];exact delimiter
  have atWidth : mid.tape (1,mid.heads 1)=some true:=by rw [heads,echo];exact width.1 v valid
  have launchRow : T mid.state (texHierarchyOrdinaryScanMaterial mid)=
      ⟨1,texHierarchyOrdinaryScanMaterial mid,fun i=>if i=0 then .right else .left⟩:=by
    rw [mode];simp [T,texHierarchyPhysicalDescriptionBoundedFieldTableMaterial,texHierarchyOrdinaryScanMaterial,end0,atWidth]
  let next:=step mid
  have launch : next=⟨1,fun i=>mid.heads i+((if i=0 then .right else .left):TwoTapes.StagedDecoder.Motion).offset,mid.tape⟩:=
    texHierarchyOrdinaryEchoMoveStepMaterial T mid _ _ launchRow
  have nextMode : next.state=1:=congrArg (fun x=>x.state) launch
  have next0 : next.heads 0=c.heads 0+Int.ofNat v+1:=by
    rw [launch];change mid.heads 0+1=_;rw [heads]
  have next1 : next.heads 1=c.heads 1+Int.ofNat v-1:=by
    rw [launch];change mid.heads 1-1=_;rw [heads]
  have nextTape : next.tape=c.tape:=(congrArg (fun x=>x.tape) launch).trans echo
  have reverse : ∀ i<v,next.tape (1,next.heads 1-Int.ofNat i)=some true:=by
    intro i hi
    let j:=v-1-i
    have small : j<v:=by dsimp [j];omega
    have addr : c.heads 1+Int.ofNat v-1-Int.ofNat i=c.heads 1+Int.ofNat j:=by dsimp [j];omega
    rw [next1,nextTape,addr]
    exact width.1 j (Nat.lt_trans small valid)
  let final:=texHierarchyPrimitiveRunMaterial step v next
  obtain ⟨back,h0,h1,tape⟩:=texHierarchyPhysicalDescriptionBoundedFieldReverseMaterial v next nextMode reverse
  have home : final.tape (1,final.heads 1)=none:=by
    rw [h1,next1,tape,nextTape,show c.heads 1+Int.ofNat v-1-Int.ofNat v=c.heads 1-1 from by omega]
    exact width.2.2
  have finish : T final.state (texHierarchyOrdinaryScanMaterial final)=
      ⟨2,texHierarchyOrdinaryScanMaterial final,fun i=>if i=1 then .right else .stay⟩:=by
    rw [back];simp [T,texHierarchyPhysicalDescriptionBoundedFieldTableMaterial,texHierarchyOrdinaryScanMaterial,home]
  have prefixRun : texHierarchyPrimitiveRunMaterial step (v+1) c=next:=texHierarchyPrimitiveRunLastStepMaterial step v c
  have actual : out=step final:=by
    have clock : paid=(v+1+v)+1:=by dsimp [paid];omega
    unfold out
    rw [clock,texHierarchyPrimitiveRunLastStepMaterial,texHierarchyPrimitiveRunAppendMaterial,prefixRun]
  have edge : step final=⟨2,fun i=>final.heads i+((if i=1 then .right else .stay):TwoTapes.StagedDecoder.Motion).offset,final.tape⟩:=
    texHierarchyOrdinaryEchoMoveStepMaterial T final _ _ finish
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [actual,edge]
  · rw [actual,edge];change final.heads 0+0=_;rw [Int.add_zero,h0,next0]
  · rw [actual,edge];change final.heads 1+1=_;rw [h1,next1];omega
  · rw [actual,edge];exact tape.trans nextTape
  · intro t ht bad
    by_cases before : t≤v
    · have prior:=(texHierarchyPhysicalDescriptionBoundedFieldForwardMaterial t c entry
        (fun i hi=>marks i (Nat.lt_of_lt_of_le hi before))
        (fun i hi=>width.1 i (Nat.lt_trans (Nat.lt_of_lt_of_le hi before) valid))).1
      exact (by decide : (0:Fin 4)≠2) (prior.symm.trans bad)
    · let j:=t-(v+1)
      have date : t=v+1+j:=by dsimp [j];omega
      have small : j≤v:=by dsimp [j];dsimp [paid] at ht;omega
      have same : texHierarchyPrimitiveRunMaterial step t c=texHierarchyPrimitiveRunMaterial step j next:=by
        rw [date,texHierarchyPrimitiveRunAppendMaterial,prefixRun]
      rw [same] at bad
      have prior:=(texHierarchyPhysicalDescriptionBoundedFieldReverseMaterial j next nextMode
        (fun i hi=>reverse i (Nat.lt_of_lt_of_le hi small))).1
      exact (by decide : (1:Fin 4)≠2) (prior.symm.trans bad)

end TwoTapes.Physical.Preparation
