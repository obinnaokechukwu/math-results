module
public import WindowTexOriginalHierarchyPhysicalBlockCopyRowsMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryClockCopyRowsMaterial
public import WindowTexOriginalHierarchyOrdinaryVirtualScheduleMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

theorem texHierarchyPhysicalBlockCopyDelimiterMaterial (guide : Fin 2)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 4) (Option Bool))
    (mode : c.state=0) (delimiter : c.tape (0,c.heads 0)≠some true) :
    let out:=texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalBlockCopyTableMaterial guide) c
    out.state=1 ∧ (∀ i,out.heads i=c.heads i-1) ∧
    (∀ z,out.tape (0,z)=c.tape (0,z)) ∧
    (∀ z,out.tape (1,z)=if z=c.heads 1 then some false else c.tape (1,z)) :=by
  intro out
  let xs:=texHierarchyOrdinaryScanMaterial c
  have row : texHierarchyPhysicalBlockCopyTableMaterial guide c.state xs=
      ⟨1,fun i=>if i=0 then xs 0 else some false,fun _=>.left⟩:=by
    simp [texHierarchyPhysicalBlockCopyTableMaterial,mode,xs,texHierarchyOrdinaryScanMaterial,delimiter]
  have stepEq : out=⟨1,fun i=>c.heads i-1,fun z=>if z.2=c.heads z.1 then
      if z.1=0 then xs 0 else some false else c.tape z⟩:=by
    unfold out texHierarchyOrdinaryStepMaterial
    change (let r:=texHierarchyPhysicalBlockCopyTableMaterial guide c.state xs
      ; ⟨r.state,fun i=>c.heads i+(r.move i).offset,
        fun z=>if z.2=c.heads z.1 then r.write z.1 else c.tape z⟩ :
        TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 4) (Option Bool))=_
    rw [row]
    rfl
  rw [stepEq]
  refine ⟨rfl,fun _=>rfl,?_,?_⟩
  · intro z
    by_cases atHead : z=c.heads 0 <;> simp [atHead,xs,texHierarchyOrdinaryScanMaterial]
  · intro z;simp

theorem texHierarchyPhysicalBlockCopyRewindStepMaterial (guide : Fin 2)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 4) (Option Bool))
    (mode : c.state=1) (mark : c.tape (guide,c.heads guide)=some true) :
    texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalBlockCopyTableMaterial guide) c=
      ⟨1,fun i=>c.heads i-1,c.tape⟩:=by
  have row : texHierarchyPhysicalBlockCopyTableMaterial guide c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨1,texHierarchyOrdinaryScanMaterial c,fun _=>.left⟩:=by
    simp [texHierarchyPhysicalBlockCopyTableMaterial,mode,texHierarchyOrdinaryScanMaterial,mark]
  exact texHierarchyOrdinaryEchoMoveStepMaterial (texHierarchyPhysicalBlockCopyTableMaterial guide) c 1 _ row

theorem texHierarchyPhysicalBlockCopyHomeStepMaterial (guide : Fin 2)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 4) (Option Bool))
    (mode : c.state=1) (sentinel : c.tape (guide,c.heads guide)≠some true) :
    texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalBlockCopyTableMaterial guide) c=
      ⟨2,fun i=>c.heads i+1,c.tape⟩:=by
  have row : texHierarchyPhysicalBlockCopyTableMaterial guide c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨2,texHierarchyOrdinaryScanMaterial c,fun _=>.right⟩:=by
    simp [texHierarchyPhysicalBlockCopyTableMaterial,mode,texHierarchyOrdinaryScanMaterial,sentinel]
  exact texHierarchyOrdinaryEchoMoveStepMaterial (texHierarchyPhysicalBlockCopyTableMaterial guide) c 2 _ row

theorem texHierarchyPhysicalBlockCopyRewindMaterial (guide : Fin 2) (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 4) (Option Bool))
    (mode : c.state=1)
    (marks : ∀ i<n,c.tape (guide,c.heads guide-Int.ofNat i)=some true) :
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalBlockCopyTableMaterial guide)) n c
    out.state=1 ∧ (∀ i,out.heads i=c.heads i-Int.ofNat n) ∧ out.tape=c.tape :=by
  induction n generalizing c with
  | zero=>
    intro out
    exact ⟨mode,fun _=>(Int.sub_zero _).symm,rfl⟩
  | succ n ih=>
    intro out
    let T:=texHierarchyPhysicalBlockCopyTableMaterial guide
    let before:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) n c
    obtain ⟨priorMode,heads,echo⟩:=ih c mode (fun i hi=>marks i (by omega))
    have lastMark : before.tape (guide,before.heads guide)=some true:=by rw [echo,heads];exact marks n (by omega)
    have paid:=texHierarchyPhysicalBlockCopyRewindStepMaterial guide before priorMode lastMark
    have reached : out=texHierarchyOrdinaryStepMaterial T before:=texHierarchyPrimitiveRunLastStepMaterial _ n c
    rw [reached,paid]
    refine ⟨rfl,?_,echo⟩
    intro i
    change before.heads i-1=c.heads i-Int.ofNat (n+1)
    rw [heads]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
    omega

/-- Genuine fixed physical copy of one symbol and exact two-head
restoration. The source can be an uninitialized blank block
(length zero), or a unary-coded word. Its real length is
determined by its delimiter, while rewind follows whichever
of source/destination is the scratch unary counter, whose
left sentinel is truly known. Every exterior destination cell
and the entire source remain unchanged. -/
theorem texHierarchyPhysicalBlockCopyMeasuredMaterial (guide : Fin 2) (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 4) (Option Bool))
    (mode : c.state=0)
    (ones : ∀ i<n,c.tape (0,c.heads 0+Int.ofNat i)=some true)
    (delimiter : c.tape (0,c.heads 0+Int.ofNat n)≠some true)
    (sentinel : c.tape (guide,c.heads guide-1)≠some true) :
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalBlockCopyTableMaterial guide)) (2*n+2) c
    out.state=2 ∧ out.heads=c.heads ∧ (∀ z,out.tape (0,z)=c.tape (0,z)) ∧
    (∀ i<n,out.tape (1,c.heads 1+Int.ofNat i)=some true) ∧
    out.tape (1,c.heads 1+Int.ofNat n)=some false ∧
    (∀ z,z<c.heads 1∨c.heads 1+Int.ofNat n<z → out.tape (1,z)=c.tape (1,z)) :=by
  intro out
  let T:=texHierarchyPhysicalBlockCopyTableMaterial guide
  let step:=texHierarchyOrdinaryStepMaterial T
  let mid:=texHierarchyPrimitiveRunMaterial step n c
  obtain ⟨prior,h0,h1,source,counter⟩:=texHierarchyPhysicalBlockCopyPrefixMaterial guide n c mode ones
  have endRead : mid.tape (0,mid.heads 0)≠some true:=by rw [h0,source];exact delimiter
  let start:=step mid
  obtain ⟨startMode,startHeads,sEcho,dWrite⟩:=texHierarchyPhysicalBlockCopyDelimiterMaterial guide mid prior endRead
  have headsAt : ∀ i : Fin 2,start.heads i=c.heads i+Int.ofNat n-1:=by
    intro i
    have cases2 : i=0∨i=1:=by omega
    rcases cases2 with eq|eq
    · subst i;rw [startHeads,h0]
    · subst i;rw [startHeads,h1]
  have sourceHold (z : Int) : start.tape (0,z)=c.tape (0,z):=(sEcho z).trans (source z)
  have marksWritten (i : Nat) (hi : i<n) : start.tape (1,c.heads 1+Int.ofNat i)=some true:=by
    rw [dWrite,h1]
    have neq : c.heads 1+Int.ofNat i≠c.heads 1+Int.ofNat n:=by simp only [Int.ofNat_eq_natCast];omega
    have range : c.heads 1≤c.heads 1+Int.ofNat i∧c.heads 1+Int.ofNat i<c.heads 1+Int.ofNat n:=by
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [ite_eq_right neq,counter,ite_eq_left range]
  have endWritten : start.tape (1,c.heads 1+Int.ofNat n)=some false:=by rw [dWrite,h1,ite_eq_left rfl]
  have exterior (z : Int) (outside : z<c.heads 1∨c.heads 1+Int.ofNat n<z) : start.tape (1,z)=c.tape (1,z):=by
    rw [dWrite,h1]
    have neq : z≠c.heads 1+Int.ofNat n:=by simp only [Int.ofNat_eq_natCast] at *;omega
    have no : ¬(c.heads 1≤z∧z<c.heads 1+Int.ofNat n):=by simp only [Int.ofNat_eq_natCast] at *;omega
    rw [ite_eq_right neq,counter,ite_eq_right no]
  have reverseMarks : ∀ i<n,start.tape (guide,start.heads guide-Int.ofNat i)=some true:=by
    intro i hi
    let j:=n-1-i
    have jn : j<n:=by dsimp [j];omega
    have pos (h : Int) : h+Int.ofNat n-1-Int.ofNat i=h+Int.ofNat j:=by
      dsimp [j];omega
    rw [headsAt,pos]
    have cases2 : guide=0∨guide=1:=by omega
    rcases cases2 with eq|eq
    · subst guide;exact (sourceHold _).trans (ones j jn)
    · subst guide;exact marksWritten j jn
  let before:=texHierarchyPrimitiveRunMaterial step n start
  obtain ⟨rewindMode,rewindHeads,rewindEcho⟩:=texHierarchyPhysicalBlockCopyRewindMaterial guide n start startMode reverseMarks
  have beforeHeads : ∀ i,before.heads i=c.heads i-1:=by
    intro i
    rw [rewindHeads,headsAt]
    simp only [Int.ofNat_eq_natCast]
    omega
  have trueSentinel : before.tape (guide,before.heads guide)≠some true:=by
    rw [rewindEcho,beforeHeads]
    have cases2 : guide=0∨guide=1:=by omega
    rcases cases2 with eq|eq
    · subst guide;rw [sourceHold];exact sentinel
    · subst guide;rw [exterior _ (Or.inl (by omega))];exact sentinel
  have finish : step before=⟨2,fun i=>before.heads i+1,before.tape⟩:=texHierarchyPhysicalBlockCopyHomeStepMaterial guide before rewindMode trueSentinel
  have actual : out=step before:=by
    have count : 2*n+2=(n+1)+(n+1):=by omega
    unfold out
    have startRun : texHierarchyPrimitiveRunMaterial step (n+1) c=start:=texHierarchyPrimitiveRunLastStepMaterial step n c
    rw [count,texHierarchyPrimitiveRunAppendMaterial step (n+1) (n+1),startRun]
    exact texHierarchyPrimitiveRunLastStepMaterial step n start
  rw [actual,finish]
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · funext i
    change before.heads i+1=c.heads i
    rw [beforeHeads]
    omega
  · intro z;rw [rewindEcho];exact sourceHold z
  · intro i hi;rw [rewindEcho];exact marksWritten i hi
  · rw [rewindEcho];exact endWritten
  · intro z hz;rw [rewindEcho];exact exterior z hz

end TwoTapes.Physical.Preparation
