module
public import WindowTexOriginalHierarchyPhysicalClockRowsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- The actual extra-tape clock controller. The last physical tape
holds the supplied unary marks as tagged Booleans. The other p work
tapes retain the interpreter's own symbols. The control is the
interpreter's current finite control, or one terminal verdict.

On a live mark, each ordinary primitive interpreter row is carried
out together with one right step of the actual clock tape. On a
decision it returns the complement. On exhausted/invalid clock it
rejects, without executing another interpreter instruction. -/
def texHierarchySameAlphabetClockedPhysicalTableMaterial {p : Nat} {Q : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q (Option Bool)) (answer : Q→Option Bool):
    TexHierarchyOrdinaryTableMaterial (p+1) (Q⊕Bool) (Option Bool):=
  fun st xs=>match st with
  | .inr verdict=>⟨.inr verdict,xs,fun _=>.stay⟩
  | .inl q=>match xs (Fin.last p) with
    | some true=>match answer q with
      | some b=>⟨.inr (!b),xs,fun _=>.stay⟩
      | none=>
        let r:=T q (fun i=>xs i.castSucc)
        ⟨.inl r.state,Fin.lastCases (some true) r.write,
          Fin.lastCases .right r.move⟩
    | _=>⟨.inr false,xs,fun _=>.stay⟩

/-- A live unread mark authorizes exactly the old physical row
and a single synchronous right movement of the separate clock
head. The clock is not charged only at simulated transitions. -/
theorem texHierarchySameAlphabetClockedPhysicalLiveRowMaterial {p : Nat} {Q : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q (Option Bool)) (answer : Q→Option Bool)
    (q : Q) (xs : Fin (p+1)→Option Bool) (scan : Fin p→Option Bool)
    (mark : xs (Fin.last p)=some true) (notDecided : answer q=none)
    (words : ∀ i,xs i.castSucc=scan i):
    let r:=T q scan
    texHierarchySameAlphabetClockedPhysicalTableMaterial T answer (.inl q) xs=
      ⟨.inl r.state,Fin.lastCases (some true) r.write,Fin.lastCases .right r.move⟩ :=by
  intro r
  have same : (fun i : Fin p=>xs i.castSucc)=scan:=by
    funext i
    rw [words i]
  simp only [texHierarchySameAlphabetClockedPhysicalTableMaterial,mark,notDecided,same,r]

/-- The valid actual decision is complemented only if a mark
remains. The decision row is a stationary echo. -/
theorem texHierarchySameAlphabetClockedPhysicalDecisionRowMaterial {p : Nat} {Q : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q (Option Bool)) (answer : Q→Option Bool)
    (q : Q) (xs : Fin (p+1)→Option Bool) (b : Bool)
    (mark : xs (Fin.last p)=some true) (decided : answer q=some b):
    texHierarchySameAlphabetClockedPhysicalTableMaterial T answer (.inl q) xs=
      ⟨.inr (!b),xs,fun _=>.stay⟩ :=by
  simp only [texHierarchySameAlphabetClockedPhysicalTableMaterial,mark,decided]

/-- At the first blank clock cell the interpreter cannot execute a
further old row, even if it just reached a decision. -/
theorem texHierarchySameAlphabetClockedPhysicalTimeoutRowMaterial {p : Nat} {Q : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q (Option Bool)) (answer : Q→Option Bool)
    (q : Q) (xs : Fin (p+1)→Option Bool) (empty : xs (Fin.last p)=some false):
    texHierarchySameAlphabetClockedPhysicalTableMaterial T answer (.inl q) xs=
      ⟨.inr false,xs,fun _=>.stay⟩ :=by
  simp only [texHierarchySameAlphabetClockedPhysicalTableMaterial,empty]

/-- Install an already constructed unary clock as an additional
ordinary tape. The clock's length is not part of the finite
control. All interpreter work tapes and heads are included verbatim. -/
def texHierarchySameAlphabetClockedPhysicalLiftMaterial {p : Nat} {Q : Type}
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q (Option Bool)) (marks : Int→Option Bool) (clockHead : Int):
    TexHierarchyOrdinaryConfigurationMaterial (p+1) (Q⊕Bool) (Option Bool):=
  ⟨.inl c.state,Fin.lastCases clockHead c.heads,
    fun z=>Fin.lastCases (marks z.2) (fun i=>c.tape (i,z.2)) z.1⟩

/-- One real physical step of the extra-tape table while an unread
mark exists is exactly the interpreter's old primitive step, with
every bit of its work tapes retained or updated as in that row and
the actual clock head advanced once. The mark tape itself is unchanged. -/
theorem texHierarchySameAlphabetClockedPhysicalLiveStepMaterial {p : Nat} {Q : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q (Option Bool)) (answer : Q→Option Bool)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q (Option Bool)) (marks : Int→Option Bool) (clockHead : Int)
    (mark : marks clockHead=some true) (notDecided : answer c.state=none):
    texHierarchyOrdinaryStepMaterial (texHierarchySameAlphabetClockedPhysicalTableMaterial T answer)
      (texHierarchySameAlphabetClockedPhysicalLiftMaterial c marks clockHead)=
    texHierarchySameAlphabetClockedPhysicalLiftMaterial (texHierarchyOrdinaryStepMaterial T c) marks (clockHead+1) :=by
  let before:=texHierarchySameAlphabetClockedPhysicalLiftMaterial c marks clockHead
  let r:=T c.state (texHierarchyOrdinaryScanMaterial c)
  let xs:=texHierarchyOrdinaryScanMaterial before
  have clockRead : xs (Fin.last p)=some true:=by
    simp only [xs,texHierarchyOrdinaryScanMaterial,before,texHierarchySameAlphabetClockedPhysicalLiftMaterial,Fin.lastCases_last,mark]
  have scanRead : ∀ i : Fin p,xs i.castSucc=texHierarchyOrdinaryScanMaterial c i:=by
    intro i
    simp only [xs,texHierarchyOrdinaryScanMaterial,before,texHierarchySameAlphabetClockedPhysicalLiftMaterial,Fin.lastCases_castSucc]
  have row : texHierarchySameAlphabetClockedPhysicalTableMaterial T answer before.state xs=
      ⟨.inl r.state,Fin.lastCases (some true) r.write,Fin.lastCases .right r.move⟩:=
    texHierarchySameAlphabetClockedPhysicalLiveRowMaterial T answer c.state xs (texHierarchyOrdinaryScanMaterial c) clockRead notDecided scanRead
  have stepEq : texHierarchyOrdinaryStepMaterial (texHierarchySameAlphabetClockedPhysicalTableMaterial T answer) before=
      ⟨.inl r.state,fun i=>before.heads i+(Fin.lastCases (motive:=fun _=>TwoTapes.StagedDecoder.Motion) .right r.move i).offset,
        fun z=>if z.2=before.heads z.1 then Fin.lastCases (some true) r.write z.1 else before.tape z⟩ :=by
    unfold texHierarchyOrdinaryStepMaterial
    change (let row:=texHierarchySameAlphabetClockedPhysicalTableMaterial T answer before.state xs
      ; ⟨row.state,fun i=>before.heads i+(row.move i).offset,
        fun z=>if z.2=before.heads z.1 then row.write z.1 else before.tape z⟩ :
          TexHierarchyOrdinaryConfigurationMaterial (p+1) (Q⊕Bool) (Option Bool))=_
    rw [row]
  change texHierarchyOrdinaryStepMaterial (texHierarchySameAlphabetClockedPhysicalTableMaterial T answer) before=_
  rw [stepEq]
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · funext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [before,texHierarchySameAlphabetClockedPhysicalLiftMaterial,Fin.lastCases_last,TwoTapes.StagedDecoder.Motion.offset]
    · simp only [before,texHierarchySameAlphabetClockedPhysicalLiftMaterial,texHierarchyOrdinaryStepMaterial,Fin.lastCases_castSucc,r]
  · funext z
    rcases z with ⟨i,z⟩
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [before,texHierarchySameAlphabetClockedPhysicalLiftMaterial,Fin.lastCases_last]
      by_cases atClock : z=clockHead <;> simp [atClock,mark]
    · simp only [before,texHierarchySameAlphabetClockedPhysicalLiftMaterial,texHierarchyOrdinaryStepMaterial,Fin.lastCases_castSucc,r]

end TwoTapes.Physical.Preparation
