module
public import WindowTexOriginalHierarchyPhysicalIndexedLiftMaterial
public import WindowTexOriginalHierarchyPhysicalClockTerminalMaterial
public import WindowTexOriginalHierarchyDescriptionFieldCodecMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- Recover the exact literal stationary row from its one
actual primitive step on a constant scanned-word tape.
This uses the physical write and head-offset observations,
not a separately elaborated row-match expression. -/
theorem texHierarchyOrdinaryStationaryRowFromStepMaterial {p : Nat} {Q Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym) (q : Q) (xs : Fin p→Sym)
    (stationary :
      let c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym:=⟨q,fun _=>0,fun z=>xs z.1⟩
      texHierarchyOrdinaryStepMaterial T c=c):
    T q xs=⟨q,xs,fun _=>.stay⟩:=by
  let row:=T q xs
  let c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym:=⟨q,fun _=>0,fun z=>xs z.1⟩
  have eq : texHierarchyOrdinaryStepMaterial T c=c:=stationary
  have state : row.state=q:=congrArg (fun z=>z.state) eq
  have write : row.write=xs:=by
    funext i
    have readback:=congrArg (fun z=>z.tape (i,0)) eq
    exact readback
  have move : row.move=(fun _=>.stay):=by
    funext i
    have head:=congrArg (fun z=>z.heads i) eq
    change (0:Int)+(row.move i).offset=0 at head
    rw [Int.zero_add] at head
    cases actual : row.move i with
    | left=>
      have bad : (-1:Int)=0:=by
        exact (congrArg Motion.offset actual).symm.trans head
      omega
    | stay=>rfl
    | right=>
      have bad : (1:Int)=0:=by
        exact (congrArg Motion.offset actual).symm.trans head
      omega
  exact texHierarchyOrdinaryInstructionExtMaterial state write move

/-- Indexed lift preserves an actual stationary row on every
large tape. We recover it via the native one-step physical
indexed projection and true parked/exterior tape custody.
The local chosen row may have opaque match auxiliaries:
no re-elaboration of those functions is needed. -/
theorem texHierarchyPhysicalIndexedEchoRowMaterial {p r : Nat} {Q Sym : Type}
    (put : Fin p→Fin r) (get : Fin r→Option (Fin p))
    (chart : ∀ i,get (put i)=some i)
    (inverse : ∀ i j,get i=some j→put j=i)
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym) (q : Q) (xs : Fin r→Sym)
    (localEcho : T q (fun i=>xs (put i))=⟨q,fun i=>xs (put i),fun _=>.stay⟩):
    texHierarchyPhysicalIndexedLiftTableMaterial put get T q xs=⟨q,xs,fun _=>.stay⟩:=by
  let c : TexHierarchyOrdinaryConfigurationMaterial r Q Sym:=⟨q,fun _=>0,fun z=>xs z.1⟩
  let lifted:=texHierarchyPhysicalIndexedLiftTableMaterial put get T
  let out:=texHierarchyOrdinaryStepMaterial lifted c
  let small:=texHierarchyPhysicalIndexedProjectMaterial put c
  have localRow : T small.state (texHierarchyOrdinaryScanMaterial small)=
      ⟨small.state,texHierarchyOrdinaryScanMaterial small,fun _=>.stay⟩:=localEcho
  have localStep : texHierarchyOrdinaryStepMaterial T small=small:=
    texHierarchyOrdinaryEchoRetagStepMaterial T small small.state localRow
  obtain ⟨projection,parked,held⟩:=texHierarchyPhysicalIndexedLiftStepMaterial put get chart T c
  have sameSmall : texHierarchyPhysicalIndexedProjectMaterial put out=small:=projection.trans localStep
  have same : out=c:=by
    apply texHierarchyOrdinaryConfigurationExtMaterial
    · exact congrArg (fun x=>x.state) sameSmall
    · funext i
      cases eq : get i with
      | none=>exact parked i eq
      | some j=>
        have idx:=inverse i j eq
        have head:=congrArg (fun x=>x.heads j) sameSmall
        have typed : out.heads (put j)=c.heads (put j):=head
        rw [idx] at typed
        exact typed
    · funext z
      rcases z with ⟨i,z⟩
      cases eq : get i with
      | none=>exact held i eq z
      | some j=>
        have idx:=inverse i j eq
        have tape:=congrArg (fun x=>x.tape (j,z)) sameSmall
        have typed : out.tape (put j,z)=c.tape (put j,z):=tape
        rw [idx] at typed
        exact typed
  exact texHierarchyOrdinaryStationaryRowFromStepMaterial lifted q xs same

end TwoTapes.Physical.Preparation
