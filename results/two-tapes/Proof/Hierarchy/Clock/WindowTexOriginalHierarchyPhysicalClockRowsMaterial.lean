module
public import WindowTexOriginalHierarchyOrdinaryPhysicalRowsMaterial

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
def texHierarchyClockedPhysicalTableMaterial {p : Nat} {Q Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym) (answer : Q→Option Bool) (blank : Sym):
    TexHierarchyOrdinaryTableMaterial (p+1) (Q⊕Bool) (Sym⊕Bool):=
  fun st xs=>match st with
  | .inr verdict=>⟨.inr verdict,xs,fun _=>.stay⟩
  | .inl q=>match xs (Fin.last p) with
    | .inr true=>match answer q with
      | some b=>⟨.inr (!b),xs,fun _=>.stay⟩
      | none=>
        let r:=T q (fun i=>match xs i.castSucc with
          | .inl w=>w
          | .inr _=>blank)
        ⟨.inl r.state,Fin.lastCases (.inr true) (fun i=>.inl (r.write i)),
          Fin.lastCases .right r.move⟩
    | _=>⟨.inr false,xs,fun _=>.stay⟩

/-- A live unread mark authorizes exactly the old physical row
and a single synchronous right movement of the separate clock
head. The clock is not charged only at simulated transitions. -/
theorem texHierarchyClockedPhysicalLiveRowMaterial {p : Nat} {Q Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym) (answer : Q→Option Bool) (blank : Sym)
    (q : Q) (xs : Fin (p+1)→Sym⊕Bool) (scan : Fin p→Sym)
    (mark : xs (Fin.last p)=.inr true) (notDecided : answer q=none)
    (words : ∀ i,xs i.castSucc=.inl (scan i)):
    let r:=T q scan
    texHierarchyClockedPhysicalTableMaterial T answer blank (.inl q) xs=
      ⟨.inl r.state,Fin.lastCases (.inr true) (fun i=>.inl (r.write i)),Fin.lastCases .right r.move⟩ :=by
  intro r
  have same : (fun i : Fin p=>match xs i.castSucc with | .inl w=>w | .inr _=>blank)=scan:=by
    funext i
    rw [words i]
  simp only [texHierarchyClockedPhysicalTableMaterial,mark,notDecided,same,r]

/-- The valid actual decision is complemented only if a mark
remains. The decision row is a stationary echo. -/
theorem texHierarchyClockedPhysicalDecisionRowMaterial {p : Nat} {Q Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym) (answer : Q→Option Bool) (blank : Sym)
    (q : Q) (xs : Fin (p+1)→Sym⊕Bool) (b : Bool)
    (mark : xs (Fin.last p)=.inr true) (decided : answer q=some b):
    texHierarchyClockedPhysicalTableMaterial T answer blank (.inl q) xs=
      ⟨.inr (!b),xs,fun _=>.stay⟩ :=by
  simp only [texHierarchyClockedPhysicalTableMaterial,mark,decided]

/-- At the first blank clock cell the interpreter cannot execute a
further old row, even if it just reached a decision. -/
theorem texHierarchyClockedPhysicalTimeoutRowMaterial {p : Nat} {Q Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym) (answer : Q→Option Bool) (blank : Sym)
    (q : Q) (xs : Fin (p+1)→Sym⊕Bool) (empty : xs (Fin.last p)=.inr false):
    texHierarchyClockedPhysicalTableMaterial T answer blank (.inl q) xs=
      ⟨.inr false,xs,fun _=>.stay⟩ :=by
  simp only [texHierarchyClockedPhysicalTableMaterial,empty]

/-- Install an already constructed unary clock as an additional
ordinary tape. The clock's length is not part of the finite
control. All interpreter work tapes and heads are included verbatim. -/
def texHierarchyClockedPhysicalLiftMaterial {p : Nat} {Q Sym : Type}
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym) (marks : Int→Bool) (clockHead : Int):
    TexHierarchyOrdinaryConfigurationMaterial (p+1) (Q⊕Bool) (Sym⊕Bool):=
  ⟨.inl c.state,Fin.lastCases clockHead c.heads,
    fun z=>Fin.lastCases (.inr (marks z.2)) (fun i=>.inl (c.tape (i,z.2))) z.1⟩

theorem texHierarchyOrdinaryConfigurationExtMaterial {p : Nat} {Q Sym : Type}
    {c d : TexHierarchyOrdinaryConfigurationMaterial p Q Sym}
    (state : c.state=d.state) (heads : c.heads=d.heads) (tape : c.tape=d.tape):c=d:=by
  cases c
  cases d
  cases state
  cases heads
  cases tape
  rfl

/-- One real physical step of the extra-tape table while an unread
mark exists is exactly the interpreter's old primitive step, with
every bit of its work tapes retained or updated as in that row and
the actual clock head advanced once. The mark tape itself is unchanged. -/
theorem texHierarchyClockedPhysicalLiveStepMaterial {p : Nat} {Q Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym) (answer : Q→Option Bool) (blank : Sym)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym) (marks : Int→Bool) (clockHead : Int)
    (mark : marks clockHead=true) (notDecided : answer c.state=none):
    texHierarchyOrdinaryStepMaterial (texHierarchyClockedPhysicalTableMaterial T answer blank)
      (texHierarchyClockedPhysicalLiftMaterial c marks clockHead)=
    texHierarchyClockedPhysicalLiftMaterial (texHierarchyOrdinaryStepMaterial T c) marks (clockHead+1) :=by
  let before:=texHierarchyClockedPhysicalLiftMaterial c marks clockHead
  let r:=T c.state (texHierarchyOrdinaryScanMaterial c)
  let xs:=texHierarchyOrdinaryScanMaterial before
  have clockRead : xs (Fin.last p)=.inr true:=by
    simp only [xs,texHierarchyOrdinaryScanMaterial,before,texHierarchyClockedPhysicalLiftMaterial,Fin.lastCases_last,mark]
  have scanRead : ∀ i : Fin p,xs i.castSucc=.inl (texHierarchyOrdinaryScanMaterial c i):=by
    intro i
    simp only [xs,texHierarchyOrdinaryScanMaterial,before,texHierarchyClockedPhysicalLiftMaterial,Fin.lastCases_castSucc]
  have row : texHierarchyClockedPhysicalTableMaterial T answer blank before.state xs=
      ⟨.inl r.state,Fin.lastCases (.inr true) (fun i=>.inl (r.write i)),Fin.lastCases .right r.move⟩:=
    texHierarchyClockedPhysicalLiveRowMaterial T answer blank c.state xs (texHierarchyOrdinaryScanMaterial c) clockRead notDecided scanRead
  have stepEq : texHierarchyOrdinaryStepMaterial (texHierarchyClockedPhysicalTableMaterial T answer blank) before=
      ⟨.inl r.state,fun i=>before.heads i+(Fin.lastCases (motive:=fun _=>TwoTapes.StagedDecoder.Motion) .right r.move i).offset,
        fun z=>if z.2=before.heads z.1 then Fin.lastCases (.inr true) (fun i=>.inl (r.write i)) z.1 else before.tape z⟩ :=by
    unfold texHierarchyOrdinaryStepMaterial
    change (let row:=texHierarchyClockedPhysicalTableMaterial T answer blank before.state xs
      ; ⟨row.state,fun i=>before.heads i+(row.move i).offset,
        fun z=>if z.2=before.heads z.1 then row.write z.1 else before.tape z⟩ :
          TexHierarchyOrdinaryConfigurationMaterial (p+1) (Q⊕Bool) (Sym⊕Bool))=_
    rw [row]
  change texHierarchyOrdinaryStepMaterial (texHierarchyClockedPhysicalTableMaterial T answer blank) before=_
  rw [stepEq]
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · funext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [before,texHierarchyClockedPhysicalLiftMaterial,Fin.lastCases_last,TwoTapes.StagedDecoder.Motion.offset]
    · simp only [before,texHierarchyClockedPhysicalLiftMaterial,texHierarchyOrdinaryStepMaterial,Fin.lastCases_castSucc,r]
  · funext z
    rcases z with ⟨i,z⟩
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [before,texHierarchyClockedPhysicalLiftMaterial,Fin.lastCases_last]
      by_cases atClock : z=clockHead <;> simp [atClock,mark]
    · simp only [before,texHierarchyClockedPhysicalLiftMaterial,texHierarchyOrdinaryStepMaterial,Fin.lastCases_castSucc,r]
      by_cases atHead : z=c.heads j <;> simp [atHead]

end TwoTapes.Physical.Preparation
