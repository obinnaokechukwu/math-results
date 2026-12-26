module
public import WindowTexOriginalHierarchyPhysicalUnaryClockCopyRowsMaterial
public import WindowTexOriginalHierarchyPhysicalPayloadSkipWholeMaterial
public import WindowTexOriginalHierarchyOrdinaryVirtualScheduleMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- Every genuinely loaded unary field cell, including a zero
delimiter, is nonblank. Thus the actual contiguous description
can be restored from any reached field boundary by a real
left sweep, without a numeric address in the finite controller. -/
theorem texHierarchyUnaryFieldsNonblankMaterial (tape : Int→Option Bool) (origin : Int)
    (fields : List Nat) (chart : TexHierarchyUnaryFieldsTapeChartMaterial tape origin fields) :
    ∀ i<texHierarchyUnaryFieldsLengthMaterial fields,tape (origin+Int.ofNat i)≠none :=by
  induction fields generalizing origin with
  | nil=>intro i hi;exact False.elim (Nat.not_lt_zero i hi)
  | cons n ns ih=>
    obtain ⟨marks,last,tail⟩:=chart
    intro i hi
    by_cases left : i<n
    · rw [marks i left];decide
    · by_cases final : i=n
      · subst i;rw [last];decide
      · let j:=i-(n+1)
        have short : j<texHierarchyUnaryFieldsLengthMaterial ns:=by
          change i<n+1+texHierarchyUnaryFieldsLengthMaterial ns at hi
          dsimp [j];omega
        have addr : origin+Int.ofNat i=origin+Int.ofNat n+1+Int.ofNat j:=by
          dsimp [j]
          omega
        rw [addr]
        exact ih _ tail j short

def texHierarchyPhysicalDescriptionHomeTableMaterial {p : Nat} (description : Fin p) :
    TexHierarchyOrdinaryTableMaterial p (Fin 3) (Option Bool) :=
  fun st xs=>
    if st=0 then ⟨1,xs,fun i=>if i=description then .left else .stay⟩
    else if st=1 then
      if xs description=none then ⟨2,xs,fun i=>if i=description then .right else .stay⟩
      else ⟨1,xs,fun i=>if i=description then .left else .stay⟩
    else ⟨st,xs,fun _=>.stay⟩

theorem texHierarchyPhysicalDescriptionHomeSweepMaterial {p : Nat} (description : Fin p) (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 3) (Option Bool)) (mode : c.state=1)
    (marked : ∀ i<n,c.tape (description,c.heads description-Int.ofNat i)≠none) :
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalDescriptionHomeTableMaterial description)) n c
    out.state=1 ∧ (∀ i,out.heads i=if i=description then c.heads i-Int.ofNat n else c.heads i) ∧ out.tape=c.tape:=by
  induction n generalizing c with
  | zero=>
    intro out
    refine ⟨mode,?_,rfl⟩
    intro i
    change c.heads i=if i=description then c.heads i-Int.ofNat 0 else c.heads i
    by_cases eq : i=description <;> simp [eq]
  | succ n ih=>
    intro out
    let T:=texHierarchyPhysicalDescriptionHomeTableMaterial description
    let before:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) n c
    obtain ⟨q,heads,echo⟩:=ih c mode (fun i hi=>marked i (by omega))
    have head : before.heads description=c.heads description-Int.ofNat n:=by rw [heads,ite_eq_left rfl]
    have bit : before.tape (description,before.heads description)≠none:=by rw [echo,head];exact marked n (by omega)
    have row : T before.state (texHierarchyOrdinaryScanMaterial before)=
        ⟨1,texHierarchyOrdinaryScanMaterial before,fun i=>if i=description then .left else .stay⟩:=by
      have qs : before.state=1:=q
      have scan : texHierarchyOrdinaryScanMaterial before description≠none:=bit
      simp [T,texHierarchyPhysicalDescriptionHomeTableMaterial,qs,scan]
    have actual : out=texHierarchyOrdinaryStepMaterial T before:=texHierarchyPrimitiveRunLastStepMaterial _ n c
    rw [actual,texHierarchyOrdinaryEchoMoveStepMaterial T before 1 _ row]
    refine ⟨rfl,?_,echo⟩
    intro i
    change before.heads i+((if i=description then .left else .stay):TwoTapes.StagedDecoder.Motion).offset=
      if i=description then c.heads i-Int.ofNat (n+1) else c.heads i
    rw [heads]
    by_cases eq : i=description
    · rw [ite_eq_left eq,ite_eq_left eq,ite_eq_left eq]
      change c.heads i-Int.ofNat n+(-1)=c.heads i-Int.ofNat (n+1)
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
      omega
    · rw [ite_eq_right eq,ite_eq_right eq,ite_eq_right eq]
      exact Int.add_zero _

/-- Read-only actual description restore from a reached
position origin+n, after the search and payload fields.
The initial launch handles the final blank if the matched row
is last; the measured sweep crosses the n genuine loaded cells,
then restores the head to origin with one paid right stroke. -/
theorem texHierarchyPhysicalDescriptionHomeMaterial {p : Nat} (description : Fin p) (n : Nat)
    (origin : Int) (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 3) (Option Bool))
    (mode : c.state=0) (head : c.heads description=origin+Int.ofNat n)
    (loaded : ∀ i<n,c.tape (description,origin+Int.ofNat i)≠none)
    (sentinel : c.tape (description,origin-1)=none) :
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalDescriptionHomeTableMaterial description)) (n+2) c
    out.state=2 ∧ out.heads description=origin ∧ (∀ i,i≠description → out.heads i=c.heads i) ∧
    out.tape=c.tape ∧
    (∀ t<n+2,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalDescriptionHomeTableMaterial description)) t c).state≠2):=by
  intro out
  let T:=texHierarchyPhysicalDescriptionHomeTableMaterial description
  let step:=texHierarchyOrdinaryStepMaterial T
  let start:=step c
  have launchRow : T c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨1,texHierarchyOrdinaryScanMaterial c,fun i=>if i=description then .left else .stay⟩:=by
    simp [T,texHierarchyPhysicalDescriptionHomeTableMaterial,mode]
  have launch : start=⟨1,fun i=>c.heads i+((if i=description then .left else .stay):TwoTapes.StagedDecoder.Motion).offset,c.tape⟩:=
    texHierarchyOrdinaryEchoMoveStepMaterial T c 1 _ launchRow
  have startQ : start.state=1:=congrArg (fun x=>x.state) launch
  have startHead : start.heads description=origin+Int.ofNat n-1:=by
    rw [launch]
    change c.heads description+((if description=description then .left else .stay):TwoTapes.StagedDecoder.Motion).offset=_
    rw [ite_eq_left rfl,head];rfl
  have startTape : start.tape=c.tape:=congrArg (fun x=>x.tape) launch
  have backward : ∀ i<n,start.tape (description,start.heads description-Int.ofNat i)≠none:=by
    intro i hi
    let j:=n-1-i
    have short : j<n:=by dsimp [j];omega
    have addr : origin+Int.ofNat n-1-Int.ofNat i=origin+Int.ofNat j:=by dsimp [j];omega
    rw [startTape,startHead,addr]
    exact loaded j short
  let before:=texHierarchyPrimitiveRunMaterial step n start
  obtain ⟨q,heads,echo⟩:=texHierarchyPhysicalDescriptionHomeSweepMaterial description n start startQ backward
  have beforeHead : before.heads description=origin-1:=by
    rw [heads,ite_eq_left rfl,startHead]
    simp only [Int.ofNat_eq_natCast]
    omega
  have beforeBlank : before.tape (description,before.heads description)=none:=by rw [echo,startTape,beforeHead];exact sentinel
  have endRow : T before.state (texHierarchyOrdinaryScanMaterial before)=
      ⟨2,texHierarchyOrdinaryScanMaterial before,fun i=>if i=description then .right else .stay⟩:=by
    have qs : before.state=1:=q
    have scan : texHierarchyOrdinaryScanMaterial before description=none:=beforeBlank
    simp [T,texHierarchyPhysicalDescriptionHomeTableMaterial,qs,scan]
  have finish : step before=⟨2,fun i=>before.heads i+((if i=description then .right else .stay):TwoTapes.StagedDecoder.Motion).offset,before.tape⟩:=
    texHierarchyOrdinaryEchoMoveStepMaterial T before 2 _ endRow
  have actual : out=step before:=by
    change texHierarchyPrimitiveRunMaterial step (n+2) c=_
    rw [show n+2=1+(n+1) by omega,texHierarchyPrimitiveRunAppendMaterial]
    exact texHierarchyPrimitiveRunLastStepMaterial step n start
  rw [actual,finish]
  refine ⟨rfl,?_,?_,echo.trans startTape,?_⟩
  · change before.heads description+((if description=description then .right else .stay):TwoTapes.StagedDecoder.Motion).offset=origin
    rw [ite_eq_left rfl,beforeHead]
    change origin-1+1=origin
    omega
  · intro i hi
    change before.heads i+((if i=description then .right else .stay):TwoTapes.StagedDecoder.Motion).offset=c.heads i
    rw [heads,ite_eq_right hi,ite_eq_right hi,launch]
    change c.heads i+((if i=description then .left else .stay):TwoTapes.StagedDecoder.Motion).offset+0=c.heads i
    rw [ite_eq_right hi]
    simp [TwoTapes.StagedDecoder.Motion.offset]
  · intro t ht impossible
    by_cases zero : t=0
    · subst t
      change c.state=2 at impossible
      rw [mode] at impossible
      exact (by decide : (0:Fin 3)≠2) impossible
    · let j:=t-1
      have date : t=1+j:=by dsimp [j];omega
      have range : j≤n:=by dsimp [j];omega
      have eq : texHierarchyPrimitiveRunMaterial step t c=texHierarchyPrimitiveRunMaterial step j start:=by
        rw [date,texHierarchyPrimitiveRunAppendMaterial]
        rfl
      change (texHierarchyPrimitiveRunMaterial step t c).state=2 at impossible
      rw [eq] at impossible
      have st:=(texHierarchyPhysicalDescriptionHomeSweepMaterial description j start startQ
        (fun i hi=>backward i (Nat.lt_of_lt_of_le hi range))).1
      exact (by decide : (1:Fin 3)≠2) (st.symm.trans impossible)

end TwoTapes.Physical.Preparation
