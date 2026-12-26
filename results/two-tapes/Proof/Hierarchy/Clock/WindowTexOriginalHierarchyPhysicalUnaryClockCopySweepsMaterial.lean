module
public import WindowTexOriginalHierarchyPhysicalUnaryClockCopyRowsMaterial
public import WindowTexOriginalHierarchyOrdinaryVirtualScheduleMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- One actual paid template copy stroke. The input remains parked,
the read-only template and output heads advance once, and precisely
one new unary clock mark is written on the output tape. -/
theorem texHierarchyPhysicalClockCopyMarkStepMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 (Fin 5) (Option Bool))
    (mode : c.state=1) (mark : c.tape (1,c.heads 1)=some true):
    let out:=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryClockCopyTableMaterial c
    out.state=1 ∧ out.heads 0=c.heads 0 ∧ out.heads 1=c.heads 1+1 ∧ out.heads 2=c.heads 2+1 ∧
    (∀ z,out.tape (0,z)=c.tape (0,z)) ∧ (∀ z,out.tape (1,z)=c.tape (1,z)) ∧
    (∀ z,out.tape (2,z)=if z=c.heads 2 then some true else c.tape (2,z)) :=by
  intro out
  let xs:=texHierarchyOrdinaryScanMaterial c
  have row : texHierarchyPhysicalUnaryClockCopyTableMaterial c.state xs=
      ⟨1,fun i=>if i=2 then some true else xs i,fun i=>if i=0 then .stay else .right⟩:=by
    rw [mode]
    exact texHierarchyClockCopyTemplateMarkRowMaterial xs mark
  have exactStep : out=⟨1,fun i=>c.heads i+((if i=0 then .stay else .right):TwoTapes.StagedDecoder.Motion).offset,
      fun z=>if z.2=c.heads z.1 then if z.1=2 then some true else xs z.1 else c.tape z⟩:=by
    unfold out texHierarchyOrdinaryStepMaterial
    rw [show texHierarchyPhysicalUnaryClockCopyTableMaterial c.state (texHierarchyOrdinaryScanMaterial c)=_ from row]
  rw [exactStep]
  refine ⟨rfl,Int.add_zero _,rfl,rfl,?_,?_,?_⟩
  · intro z
    by_cases atHead : z=c.heads 0 <;> simp [atHead,xs,texHierarchyOrdinaryScanMaterial]
  · intro z
    by_cases atHead : z=c.heads 1 <;> simp [atHead,xs,texHierarchyOrdinaryScanMaterial]
  · intro z
    simp

/-- A whole measured forward template copy of exactly m physical
one-strokes, leaving the external input and template tapes entirely
untouched. The traversed output segment now has real unary marks,
and every output address outside it is unchanged. -/
theorem texHierarchyPhysicalClockCopyMarksMaterial (m : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 (Fin 5) (Option Bool))
    (mode : c.state=1) (marks : ∀ i<m,c.tape (1,c.heads 1+Int.ofNat i)=some true):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryClockCopyTableMaterial) m c
    out.state=1 ∧ out.heads 0=c.heads 0 ∧ out.heads 1=c.heads 1+Int.ofNat m ∧ out.heads 2=c.heads 2+Int.ofNat m ∧
    (∀ z,out.tape (0,z)=c.tape (0,z)) ∧ (∀ z,out.tape (1,z)=c.tape (1,z)) ∧
    (∀ z,out.tape (2,z)=if c.heads 2≤z∧z<c.heads 2+Int.ofNat m then some true else c.tape (2,z)) :=by
  induction m generalizing c with
  | zero=>
    intro out
    refine ⟨mode,rfl,?_,?_,fun _=>rfl,fun _=>rfl,?_⟩
    · exact (Int.add_zero _).symm
    · exact (Int.add_zero _).symm
    · intro z
      change c.tape (2,z)=(if c.heads 2≤z∧z<c.heads 2+Int.ofNat 0 then some true else c.tape (2,z))
      have outside : ¬(c.heads 2≤z∧z<c.heads 2+Int.ofNat 0):=by
        simp only [Int.ofNat_eq_natCast,Int.natCast_zero,Int.add_zero]
        omega
      rw [ite_eq_right outside]
  | succ m ih=>
    intro out
    let before:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryClockCopyTableMaterial) m c
    obtain ⟨beforeMode,h0,h1,h2,inEcho,templateEcho,output⟩:=ih c mode (fun i hi=>marks i (by omega))
    have nextMark : before.tape (1,before.heads 1)=some true:=by rw [h1,templateEcho];exact marks m (by omega)
    obtain ⟨done,final0,final1,final2,finIn,finTemplate,finOut⟩:=texHierarchyPhysicalClockCopyMarkStepMaterial before beforeMode nextMark
    have same : out=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryClockCopyTableMaterial before:=
      texHierarchyPrimitiveRunLastStepMaterial _ m c
    rw [same]
    refine ⟨done,final0.trans h0,?_,?_,?_,?_,?_⟩
    · rw [final1,h1]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
      omega
    · rw [final2,h2]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
      omega
    · intro z
      exact (finIn z).trans (inEcho z)
    · intro z
      exact (finTemplate z).trans (templateEcho z)
    · intro z
      rw [finOut,h2]
      by_cases atEnd : z=c.heads 2+Int.ofNat m
      · have inside : c.heads 2≤z∧z<c.heads 2+Int.ofNat (m+1):=by
          simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one] at atEnd ⊢
          omega
        rw [ite_eq_left atEnd,ite_eq_left inside]
      · rw [ite_eq_right atEnd,output]
        have sameRange : (c.heads 2≤z∧z<c.heads 2+Int.ofNat m)↔
            (c.heads 2≤z∧z<c.heads 2+Int.ofNat (m+1)):=by
          simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one] at atEnd ⊢
          omega
        by_cases inside : c.heads 2≤z∧z<c.heads 2+Int.ofNat m
        · rw [ite_eq_left inside,ite_eq_left (sameRange.mp inside)]
        · have outside : ¬(c.heads 2≤z∧z<c.heads 2+Int.ofNat (m+1)):=fun yes=>inside (sameRange.mpr yes)
          rw [ite_eq_right inside,ite_eq_right outside]

/-- An actual single read-only left rewind stroke on a known
template one. No input/output movement or work tape change occurs. -/
theorem texHierarchyPhysicalClockRewindMarkStepMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 (Fin 5) (Option Bool))
    (mode : c.state=2) (mark : c.tape (1,c.heads 1)=some true):
    texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryClockCopyTableMaterial c=
      ⟨2,fun i=>c.heads i+((if i=1 then .left else .stay):TwoTapes.StagedDecoder.Motion).offset,c.tape⟩:=by
  apply texHierarchyOrdinaryEchoMoveStepMaterial
  rw [mode]
  exact texHierarchyClockCopyTemplateRewindRowMaterial _ mark

/-- Exactly m paid read-only rewind strokes return along those m
actual template ones, with no movement of the input or output and
no write to either of them or the template. -/
theorem texHierarchyPhysicalClockRewindMarksMaterial (m : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 (Fin 5) (Option Bool))
    (mode : c.state=2) (marks : ∀ i<m,c.tape (1,c.heads 1-Int.ofNat i)=some true):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryClockCopyTableMaterial) m c
    out.state=2 ∧ out.heads 0=c.heads 0 ∧ out.heads 1=c.heads 1-Int.ofNat m ∧ out.heads 2=c.heads 2 ∧ out.tape=c.tape :=by
  induction m generalizing c with
  | zero=>
    intro out
    exact ⟨mode,rfl,(Int.sub_zero _).symm,rfl,rfl⟩
  | succ m ih=>
    intro out
    let before:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryClockCopyTableMaterial) m c
    obtain ⟨beforeMode,h0,h1,h2,oldTape⟩:=ih c mode (fun i hi=>marks i (by omega))
    have nextMark : before.tape (1,before.heads 1)=some true:=by rw [oldTape,h1];exact marks m (by omega)
    have final:=texHierarchyPhysicalClockRewindMarkStepMaterial before beforeMode nextMark
    have same : out=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryClockCopyTableMaterial before:=
      texHierarchyPrimitiveRunLastStepMaterial _ m c
    rw [same,final]
    refine ⟨rfl,?_,?_,?_,oldTape⟩
    · change before.heads 0+0=c.heads 0
      rw [Int.add_zero,h0]
    · change before.heads 1+(-1)=c.heads 1-Int.ofNat (m+1)
      rw [h1]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
      omega
    · change before.heads 2+0=c.heads 2
      rw [Int.add_zero,h2]

end TwoTapes.Physical.Preparation
