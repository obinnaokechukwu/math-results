module
public import WindowTexOriginalHierarchyPhysicalBlockCopyMeasuredMaterial
public import WindowTexOriginalHierarchyPhysicalTwoHeadLiftRunMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

theorem texHierarchyPhysicalBlockCopyFirstMaterial (guide : Fin 2) (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 4) (Option Bool))
    (mode : c.state=0)
    (ones : ∀ i<n,c.tape (0,c.heads 0+Int.ofNat i)=some true)
    (delimiter : c.tape (0,c.heads 0+Int.ofNat n)≠some true)
    (_sentinel : c.tape (guide,c.heads guide-1)≠some true) :
    ∀ t<2*n+2,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalBlockCopyTableMaterial guide)) t c).state≠2 :=by
  intro t ht impossible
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
  by_cases left : t≤n
  · have priorState:=(texHierarchyPhysicalBlockCopyPrefixMaterial guide t c mode (fun i hi=>ones i (Nat.lt_of_lt_of_le hi left))).1
    exact (by decide : (0:Fin 4)≠2) (priorState.symm.trans impossible)
  · let j:=t-(n+1)
    have date : t=n+1+j:=by dsimp [j];omega
    have range : j≤n:=by dsimp [j];omega
    have runStart : texHierarchyPrimitiveRunMaterial step (n+1) c=start:=texHierarchyPrimitiveRunLastStepMaterial step n c
    have actualPrefix : texHierarchyPrimitiveRunMaterial step t c=texHierarchyPrimitiveRunMaterial step j start:=by
      rw [date,texHierarchyPrimitiveRunAppendMaterial,runStart]
    have priorState:=(texHierarchyPhysicalBlockCopyRewindMaterial guide j start startMode
      (fun i hi=>reverseMarks i (Nat.lt_of_lt_of_le hi range))).1
    change (texHierarchyPrimitiveRunMaterial step t c).state=2 at impossible
    rw [actualPrefix] at impossible
    exact (by decide : (1:Fin 4)≠2) (priorState.symm.trans impossible)

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation

/-- Same actual encoded block transfer mounted on any two
distinct designated heads of a larger fixed ordinary machine.
All other tapes and heads have true byte custody. The finite
guide selector chooses the actual scratch side. -/
theorem texHierarchyPhysicalBlockCopyLiftedMaterial {p : Nat} (source target : Fin p)
    (apart : source≠target) (guide : Fin 2)
    (n : Nat) (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 4) (Option Bool)) (mode : c.state=0)
    (ones : ∀ i<n,c.tape (source,c.heads source+Int.ofNat i)=some true)
    (delimiter : c.tape (source,c.heads source+Int.ofNat n)≠some true)
    (sentinel : let g:=if guide=0 then source else target
      c.tape (g,c.heads g-1)≠some true) :
    let T:=texHierarchyTwoHeadLiftTableMaterial source target (texHierarchyPhysicalBlockCopyTableMaterial guide)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (2*n+2) c
    out.state=2 ∧ out.heads=c.heads ∧ (∀ z,out.tape (source,z)=c.tape (source,z)) ∧
    (∀ i<n,out.tape (target,c.heads target+Int.ofNat i)=some true) ∧
    out.tape (target,c.heads target+Int.ofNat n)=some false ∧
    (∀ z,z<c.heads target∨c.heads target+Int.ofNat n<z → out.tape (target,z)=c.tape (target,z)) ∧
    (∀ i,i≠target → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<2*n+2,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state≠2) :=by
  intro T out
  let U:=texHierarchyPhysicalBlockCopyTableMaterial guide
  let seed:=texHierarchyTwoHeadProjectMaterial source target c
  let small:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (2*n+2) seed
  have home : seed.tape (guide,seed.heads guide-1)≠some true:=sentinel
  obtain ⟨done,headEq,echo,marks,endMark,exterior⟩:=texHierarchyPhysicalBlockCopyMeasuredMaterial guide n seed mode ones delimiter home
  have first:=texHierarchyPhysicalBlockCopyFirstMaterial guide n seed mode ones delimiter home
  obtain ⟨project,parked,outerEcho⟩:=texHierarchyTwoHeadLiftRunMaterial source target apart U c (2*n+2)
  have state : out.state=small.state:=congrArg (fun x=>x.state) project
  have sourceHead : out.heads source=c.heads source:=(congrArg (fun x=>x.heads 0) project).trans (congrFun headEq 0)
  have targetHead : out.heads target=c.heads target:=(congrArg (fun x=>x.heads 1) project).trans (congrFun headEq 1)
  have allHeads : out.heads=c.heads:=by
    funext i
    by_cases atSource : i=source
    · subst i;exact sourceHead
    · by_cases atTarget : i=target
      · subst i;exact targetHead
      · exact parked i atSource atTarget
  have sourceTape (z : Int) : out.tape (source,z)=c.tape (source,z):=(congrArg (fun x=>x.tape (0,z)) project).trans (echo z)
  have targetTape (z : Int) : out.tape (target,z)=small.tape (1,z):=congrArg (fun x=>x.tape (1,z)) project
  refine ⟨state.trans done,allHeads,sourceTape,?_,?_,?_,?_,?_⟩
  · intro i hi;exact (targetTape _).trans (marks i hi)
  · exact (targetTape _).trans endMark
  · intro z hz;exact (targetTape z).trans (exterior z hz)
  · intro i hi z
    by_cases atSource : i=source
    · subst i;exact sourceTape z
    · exact outerEcho i atSource hi z
  · intro t ht impossible
    have eq:=(texHierarchyTwoHeadLiftRunMaterial source target apart U c t).1
    have stateEq : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) t seed).state:=congrArg (fun x=>x.state) eq
    exact first t ht (stateEq.symm.trans impossible)

end TwoTapes.Physical.Preparation
