module
public import WindowTexOriginalHierarchyPhysicalDescriptionBoundedFieldMaterial
public import WindowTexOriginalHierarchyPhysicalDescriptionPlainFieldMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

def texHierarchyDescriptionFieldBoundedMaterial (i : Fin 8):Bool :=
  decide (i.val=1∨i.val=2∨i.val=4∨i.val=5)

def texHierarchyDescriptionFieldMotionMaterial (i : Fin 8):Bool :=
  decide (i.val=6∨i.val=7)

def texHierarchyDescriptionFieldNextMaterial (i : Fin 8):Fin 8:=
  ⟨(i.val+1)%8,Nat.mod_lt _ (by decide)⟩

/-- Control is an actual finite row-field position, the
selected physical field bank, or a final accept/reject.
A blank is successful only at a true row boundary.
Width/range checks run on actual physical fields before
the interpreter is ever permitted to read the description. -/
abbrev TexHierarchyPhysicalDescriptionValidatorControlMaterial:=Fin 8⊕((Fin 8×Fin 4)⊕((Fin 8×Fin 5)⊕Bool))

def texHierarchyPhysicalDescriptionValidatorTableMaterial :
    TexHierarchyOrdinaryTableMaterial 2 TexHierarchyPhysicalDescriptionValidatorControlMaterial (Option Bool):=
  fun st xs=>match st with
  | .inl j=>
    if xs 0=none then
      ⟨.inr (.inr (.inr (decide (j=0)))),xs,fun _=>.stay⟩
    else if texHierarchyDescriptionFieldBoundedMaterial j then
      ⟨.inr (.inl (j,0)),xs,fun _=>.stay⟩
    else ⟨.inr (.inr (.inl (j,0))),xs,fun _=>.stay⟩
  | .inr (.inl (j,q))=>
    if q=2 then ⟨.inl (texHierarchyDescriptionFieldNextMaterial j),xs,fun _=>.stay⟩
    else if q=3 then ⟨.inr (.inr (.inr false)),xs,fun _=>.stay⟩
    else
      let r:=texHierarchyPhysicalDescriptionBoundedFieldTableMaterial q xs
      ⟨.inr (.inl (j,r.state)),r.write,r.move⟩
  | .inr (.inr (.inl (j,q)))=>
    if q=3 then ⟨.inl (texHierarchyDescriptionFieldNextMaterial j),xs,fun _=>.stay⟩
    else if q=4 then ⟨.inr (.inr (.inr false)),xs,fun _=>.stay⟩
    else
      let r:=texHierarchyPhysicalDescriptionPlainFieldTableMaterial (texHierarchyDescriptionFieldMotionMaterial j) q xs
      ⟨.inr (.inr (.inl (j,r.state))),r.write,r.move⟩
  | .inr (.inr (.inr verdict))=>⟨.inr (.inr (.inr verdict)),xs,fun _=>.stay⟩

def texHierarchyPhysicalDescriptionValidatorFieldPaidMaterial (j : Fin 8) (v : Nat):Nat :=
  if texHierarchyDescriptionFieldBoundedMaterial j then 1+(2*v+2)+1 else 1+(v+1)+1

/-- Bounded symbol proof chart; valid field prefix only
visits forward or return control, never either terminal. -/
theorem texHierarchyPhysicalDescriptionBoundedFieldLiveMaterial (a v : Nat) (valid : v<a)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 4) (Option Bool))
    (entry : c.state=0)
    (marks : ∀ i<v,c.tape (0,c.heads 0+Int.ofNat i)=some true)
    (delimiter : c.tape (0,c.heads 0+Int.ofNat v)=some false)
    (width : TexHierarchyPhysicalUnaryOperandMaterial c 1 (c.heads 1) a):
    ∀ t<2*v+2, (texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionBoundedFieldTableMaterial) t c).state≠2 ∧
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionBoundedFieldTableMaterial) t c).state≠3:=by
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
  intro t ht
  by_cases before : t≤v
  · have prior:=(texHierarchyPhysicalDescriptionBoundedFieldForwardMaterial t c entry
      (fun i hi=>marks i (Nat.lt_of_lt_of_le hi before))
      (fun i hi=>width.1 i (Nat.lt_trans (Nat.lt_of_lt_of_le hi before) valid))).1
    rw [prior]
    decide
  · let j:=t-(v+1)
    have date : t=v+1+j:=by dsimp [j];omega
    have small : j≤v:=by dsimp [j];omega
    have prefixRun : texHierarchyPrimitiveRunMaterial step (v+1) c=next:=texHierarchyPrimitiveRunLastStepMaterial step v c
    have same : texHierarchyPrimitiveRunMaterial step t c=texHierarchyPrimitiveRunMaterial step j next:=by
      rw [date,texHierarchyPrimitiveRunAppendMaterial,prefixRun]
    change (texHierarchyPrimitiveRunMaterial step t c).state≠2 ∧ (texHierarchyPrimitiveRunMaterial step t c).state≠3
    rw [same]
    have prior:=(texHierarchyPhysicalDescriptionBoundedFieldReverseMaterial j next nextMode
      (fun i hi=>reverse i (Nat.lt_of_lt_of_le hi small))).1
    rw [prior]
    decide

/-- Actual field-bank projection while its physical control
is neither success nor reject. -/
theorem texHierarchyPhysicalDescriptionValidatorBoundedPrefixMaterial (j : Fin 8) (t : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 4) (Option Bool))
    (live : ∀ i<t,let q:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionBoundedFieldTableMaterial) i c).state
      ; q≠2 ∧ q≠3):
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionValidatorTableMaterial) t
      (texHierarchyOrdinaryRetagMaterial (fun q=>.inr (.inl (j,q))) c)=
    texHierarchyOrdinaryRetagMaterial (fun q=>.inr (.inl (j,q)))
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionBoundedFieldTableMaterial) t c):=by
  induction t generalizing c with
  | zero=>rfl
  | succ t ih=>
    let T:=texHierarchyPhysicalDescriptionBoundedFieldTableMaterial
    let U:=texHierarchyPhysicalDescriptionValidatorTableMaterial
    let next:=texHierarchyOrdinaryStepMaterial T c
    let retag : Fin 4 → TexHierarchyPhysicalDescriptionValidatorControlMaterial:=fun q=>.inr (.inl (j,q))
    have active:=live 0 (Nat.zero_lt_succ _)
    have n2 : c.state≠2:=active.1
    have n3 : c.state≠3:=active.2
    have one : texHierarchyOrdinaryStepMaterial U (texHierarchyOrdinaryRetagMaterial retag c)=
      texHierarchyOrdinaryRetagMaterial retag next:=by
      simp only [U,retag,texHierarchyOrdinaryStepMaterial,texHierarchyOrdinaryRetagMaterial,
        texHierarchyPhysicalDescriptionValidatorTableMaterial,ite_eq_right n2,ite_eq_right n3]
      rfl
    have future : ∀ i<t,let q:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) i next).state
      ;q≠2∧q≠3:=fun i hi=>live (i+1) (Nat.succ_lt_succ hi)
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) t
      (texHierarchyOrdinaryStepMaterial U (texHierarchyOrdinaryRetagMaterial retag c))=_
    rw [one]
    exact ih next future

theorem texHierarchyPhysicalDescriptionValidatorPlainPrefixMaterial (j : Fin 8) (t : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 5) (Option Bool))
    (live : ∀ i<t,let q:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalDescriptionPlainFieldTableMaterial
      (texHierarchyDescriptionFieldMotionMaterial j))) i c).state; q.val<3):
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionValidatorTableMaterial) t
      (texHierarchyOrdinaryRetagMaterial (fun q=>.inr (.inr (.inl (j,q)))) c)=
    texHierarchyOrdinaryRetagMaterial (fun q=>.inr (.inr (.inl (j,q))))
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalDescriptionPlainFieldTableMaterial
      (texHierarchyDescriptionFieldMotionMaterial j))) t c):=by
  induction t generalizing c with
  | zero=>rfl
  | succ t ih=>
    let T:=texHierarchyPhysicalDescriptionPlainFieldTableMaterial (texHierarchyDescriptionFieldMotionMaterial j)
    let U:=texHierarchyPhysicalDescriptionValidatorTableMaterial
    let next:=texHierarchyOrdinaryStepMaterial T c
    let retag : Fin 5 → TexHierarchyPhysicalDescriptionValidatorControlMaterial:=fun q=>.inr (.inr (.inl (j,q)))
    have active:=live 0 (Nat.zero_lt_succ _)
    change c.state.val<3 at active
    have nt : c.state≠3:=by intro eq;have v:=congrArg Fin.val eq;change c.state.val=3 at v;omega
    have nr : c.state≠4:=by intro eq;have v:=congrArg Fin.val eq;change c.state.val=4 at v;omega
    have one : texHierarchyOrdinaryStepMaterial U (texHierarchyOrdinaryRetagMaterial retag c)=
      texHierarchyOrdinaryRetagMaterial retag next:=by
      simp only [U,retag,texHierarchyOrdinaryStepMaterial,texHierarchyOrdinaryRetagMaterial,
        texHierarchyPhysicalDescriptionValidatorTableMaterial,ite_eq_right nt,ite_eq_right nr]
      rfl
    have future : ∀ i<t,let q:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) i next).state
      ;q.val<3:=fun i hi=>live (i+1) (Nat.succ_lt_succ hi)
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) t
      (texHierarchyOrdinaryStepMaterial U (texHierarchyOrdinaryRetagMaterial retag c))=_
    rw [one]
    exact ih next future

end TwoTapes.Physical.Preparation
