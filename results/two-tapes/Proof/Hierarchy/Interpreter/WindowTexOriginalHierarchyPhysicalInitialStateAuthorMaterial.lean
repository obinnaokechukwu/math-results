module
public import WindowTexOriginalHierarchyPhysicalUnaryAppendMaterial
public import WindowTexOriginalHierarchyPhysicalLambdaFrameMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryClockCopyRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- The canonical machine start is exactly state 2. Real
two marks and delimiter are authored at the selected state
tape; two left movements restore its origin. -/
def texHierarchyPhysicalInitialStateTableMaterial {p : Nat} (s : Fin p):
    TexHierarchyOrdinaryTableMaterial p (Fin 5) (Option Bool):=
  fun q xs=>
    if q=0 then ⟨1,fun i=>if i=s then some true else xs i,fun i=>if i=s then .right else .stay⟩
    else if q=1 then ⟨2,fun i=>if i=s then some true else xs i,fun i=>if i=s then .right else .stay⟩
    else if q=2 then ⟨3,fun i=>if i=s then some false else xs i,fun i=>if i=s then .left else .stay⟩
    else if q=3 then ⟨4,xs,fun i=>if i=s then .left else .stay⟩
    else ⟨4,xs,fun _=>.stay⟩

theorem texHierarchyPhysicalInitialStateMaterial {p : Nat} (s : Fin p)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 5) (Option Bool)) (entry : c.state=0)
    (home : c.tape (s,c.heads s-1)=none):
    let T:=texHierarchyPhysicalInitialStateTableMaterial s
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) 4 c
    out.state=4 ∧ out.heads=c.heads ∧ TexHierarchyPhysicalUnaryOperandMaterial out s (out.heads s) 2 ∧
    (∀ i,i≠s →∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<4,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state≠4):=by
  intro T out
  let step:=texHierarchyOrdinaryStepMaterial T
  let c1:=step c
  let c2:=step c1
  let c3:=step c2
  have r0 : T c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨1,fun i=>if i=s then some true else texHierarchyOrdinaryScanMaterial c i,fun i=>if i=s then .right else .stay⟩:=by
    rw [entry] <;> rfl
  obtain ⟨s1,h1,w1,e1⟩:=texHierarchyOrdinarySingleWriteStepMaterial T s c 1 (some true) _ r0
  have head1 : c1.heads s=c.heads s+1:=by rw [h1 s,ite_eq_left rfl] <;> rfl
  have r1 : T c1.state (texHierarchyOrdinaryScanMaterial c1)=
      ⟨2,fun i=>if i=s then some true else texHierarchyOrdinaryScanMaterial c1 i,fun i=>if i=s then .right else .stay⟩:=by
    rw [show c1.state=1 from s1] <;> rfl
  obtain ⟨s2,h2,w2,e2⟩:=texHierarchyOrdinarySingleWriteStepMaterial T s c1 2 (some true) _ r1
  have head2 : c2.heads s=c.heads s+2:=by
    rw [h2 s,ite_eq_left rfl,head1]
    change c.heads s+1+1=c.heads s+2
    omega
  have r2 : T c2.state (texHierarchyOrdinaryScanMaterial c2)=
      ⟨3,fun i=>if i=s then some false else texHierarchyOrdinaryScanMaterial c2 i,fun i=>if i=s then .left else .stay⟩:=by
    rw [show c2.state=2 from s2] <;> rfl
  obtain ⟨s3,h3,w3,e3⟩:=texHierarchyOrdinarySingleWriteStepMaterial T s c2 3 (some false) _ r2
  have head3 : c3.heads s=c.heads s+1:=by
    rw [h3 s,ite_eq_left rfl,head2]
    change c.heads s+2+(-1)=c.heads s+1
    omega
  have r3 : T c3.state (texHierarchyOrdinaryScanMaterial c3)=
      ⟨4,texHierarchyOrdinaryScanMaterial c3,fun i=>if i=s then .left else .stay⟩:=by
    rw [show c3.state=3 from s3] <;> rfl
  have actual : out=⟨4,fun i=>c3.heads i+((if i=s then .left else .stay):TwoTapes.StagedDecoder.Motion).offset,c3.tape⟩:=
    texHierarchyOrdinaryEchoMoveStepMaterial T c3 4 _ r3
  have tapeEq : out.tape=c3.tape:=congrArg (fun v=>v.tape) actual
  have window (z : Int) : out.tape (s,z)=
      if z=c.heads s+2 then some false else if z=c.heads s+1 then some true
      else if z=c.heads s then some true else c.tape (s,z):=by
    rw [tapeEq,w3 z,head2,w2 z,head1,w1 z]
  have heads : out.heads=c.heads:=by
    funext i
    by_cases atState : i=s
    · subst i
      rw [actual]
      change c3.heads s+((if s=s then .left else .stay):TwoTapes.StagedDecoder.Motion).offset=c.heads s
      rw [ite_eq_left rfl]
      change c3.heads s-1=c.heads s
      rw [head3];omega
    · rw [actual]
      change c3.heads i+((if i=s then .left else .stay):TwoTapes.StagedDecoder.Motion).offset=c.heads i
      rw [ite_eq_right atState,h3 i,ite_eq_right atState,h2 i,ite_eq_right atState,h1 i,ite_eq_right atState]
      change c.heads i+0+0+0+0=c.heads i
      omega
  refine ⟨congrArg (fun v=>v.state) actual,heads,?_,?_,?_⟩
  · rw [heads]
    refine ⟨?_,?_,?_⟩
    · intro i hi
      have values : i=0∨i=1:=by omega
      rcases values with rfl|rfl
      · change out.tape (s,c.heads s+0)=some true
        rw [Int.add_zero,window,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left rfl]
      · change out.tape (s,c.heads s+1)=some true
        rw [window,ite_eq_right (by omega),ite_eq_left rfl]
    · change out.tape (s,c.heads s+2)=some false
      rw [window,ite_eq_left rfl]
    · rw [window,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      exact home
  · intro i hi z;rw [tapeEq,e3 i hi z,e2 i hi z,e1 i hi z]
  · intro t ht impossible
    have values : t=0∨t=1∨t=2∨t=3:=by omega
    rcases values with rfl|rfl|rfl|rfl
    · exact (by decide : (0:Fin 5)≠4) (entry.symm.trans impossible)
    · exact (by decide : (1:Fin 5)≠4) (s1.symm.trans impossible)
    · exact (by decide : (2:Fin 5)≠4) (s2.symm.trans impossible)
    · exact (by decide : (3:Fin 5)≠4) (s3.symm.trans impossible)

end TwoTapes.Physical.Preparation
