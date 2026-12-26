module
public import WindowTexOriginalHierarchyPhysicalInputLengthMeasuredMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

theorem texHierarchyPhysicalInputLengthFirstMaterial (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 4) (Option Bool))
    (mode : c.state=0)
    (ones : ∀ i<n,c.tape (0,c.heads 0+Int.ofNat i)≠none)
    (delimiter : c.tape (0,c.heads 0+Int.ofNat n)=none)
    (_sentinel : c.tape (1,c.heads 1-1)≠some true) :
    ∀ t<2*n+2,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalInputLengthTableMaterial)) t c).state≠2 :=by
  intro t ht impossible
  let T:=texHierarchyPhysicalInputLengthTableMaterial
  let step:=texHierarchyOrdinaryStepMaterial T
  let mid:=texHierarchyPrimitiveRunMaterial step n c
  obtain ⟨prior,h0,h1,source,counter⟩:=texHierarchyPhysicalInputLengthPrefixMaterial n c mode ones
  have endRead : mid.tape (0,mid.heads 0)=none:=by rw [h0,source];exact delimiter
  let start:=step mid
  obtain ⟨startMode,startHeads,_sEcho,dWrite⟩:=texHierarchyPhysicalInputLengthDelimiterMaterial mid prior endRead
  have headsAt : ∀ i : Fin 2,start.heads i=c.heads i+Int.ofNat n-1:=by
    intro i
    have cases2 : i=0∨i=1:=by omega
    rcases cases2 with eq|eq
    · subst i;rw [startHeads,h0]
    · subst i;rw [startHeads,h1]
  have marksWritten (i : Nat) (hi : i<n) : start.tape (1,c.heads 1+Int.ofNat i)=some true:=by
    rw [dWrite,h1]
    have neq : c.heads 1+Int.ofNat i≠c.heads 1+Int.ofNat n:=by simp only [Int.ofNat_eq_natCast];omega
    have range : c.heads 1≤c.heads 1+Int.ofNat i∧c.heads 1+Int.ofNat i<c.heads 1+Int.ofNat n:=by
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [ite_eq_right neq,counter,ite_eq_left range]
  have reverseMarks : ∀ i<n,start.tape (1,start.heads 1-Int.ofNat i)=some true:=by
    intro i hi
    let j:=n-1-i
    have jn : j<n:=by dsimp [j];omega
    have pos (h : Int) : h+Int.ofNat n-1-Int.ofNat i=h+Int.ofNat j:=by
      dsimp [j];omega
    rw [headsAt,pos]
    exact marksWritten j jn
  by_cases left : t≤n
  · have priorState:=(texHierarchyPhysicalInputLengthPrefixMaterial t c mode (fun i hi=>ones i (Nat.lt_of_lt_of_le hi left))).1
    exact (by decide : (0:Fin 4)≠2) (priorState.symm.trans impossible)
  · let j:=t-(n+1)
    have date : t=n+1+j:=by dsimp [j];omega
    have range : j≤n:=by dsimp [j];omega
    have runStart : texHierarchyPrimitiveRunMaterial step (n+1) c=start:=texHierarchyPrimitiveRunLastStepMaterial step n c
    have actualPrefix : texHierarchyPrimitiveRunMaterial step t c=texHierarchyPrimitiveRunMaterial step j start:=by
      rw [date,texHierarchyPrimitiveRunAppendMaterial,runStart]
    have priorState:=(texHierarchyPhysicalInputLengthRewindMaterial j start startMode
      (fun i hi=>reverseMarks i (Nat.lt_of_lt_of_le hi range))).1
    change (texHierarchyPrimitiveRunMaterial step t c).state=2 at impossible
    rw [actualPrefix] at impossible
    exact (by decide : (1:Fin 4)≠2) (priorState.symm.trans impossible)

end TwoTapes.Physical.Preparation
