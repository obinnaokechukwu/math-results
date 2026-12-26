module
public import WindowTexOriginalHierarchyPhysicalUnaryAppendMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryClockCopyRowsMaterial
public import WindowTexOriginalHierarchyPhysicalEncodedBlocksInvariantMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- A real four-row input-symbol author. Source bit remains
scanned at input tape 0; work block tape 2 receives the
canonical unary code 1 or 2. It returns its work head to the
block origin. No numerical width or position is control. -/
def texHierarchyPhysicalInputBlockWriteTableMaterial :
    TexHierarchyOrdinaryTableMaterial 3 (Fin 5) (Option Bool) :=
  fun q xs=>
    if q=0 then ⟨1,fun i=>if i=2 then some true else xs i,fun i=>if i=2 then .right else .stay⟩
    else if q=1 then ⟨2,fun i=>if i=2 then some (decide (xs 0=some true)) else xs i,fun i=>if i=2 then .right else .stay⟩
    else if q=2 then ⟨3,fun i=>if i=2 then some false else xs i,fun i=>if i=2 then .left else .stay⟩
    else if q=3 then ⟨4,xs,fun i=>if i=2 then .left else .stay⟩
    else ⟨4,xs,fun _=>.stay⟩

theorem texHierarchyPhysicalInputBlockWriteMaterial (c : TexHierarchyOrdinaryConfigurationMaterial 3 (Fin 5) (Option Bool))
    (entry : c.state=0) (b : Bool) (bit : c.tape (0,c.heads 0)=some b) :
    let T:=texHierarchyPhysicalInputBlockWriteTableMaterial
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) 4 c
    out.state=4 ∧ out.heads=c.heads ∧
    TexHierarchyPhysicalEncodedSymbolMaterial (fun z=>out.tape (2,z)) (c.heads 2) (if b then 2 else 1) ∧
    (∀ z,z<c.heads 2∨c.heads 2+2<z → out.tape (2,z)=c.tape (2,z)) ∧
    (∀ i,i≠2 → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<4,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state≠4) :=by
  intro T out
  let step:=texHierarchyOrdinaryStepMaterial T
  let c1:=step c
  let c2:=step c1
  let c3:=step c2
  have r0 : T c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨1,fun i=>if i=2 then some true else texHierarchyOrdinaryScanMaterial c i,fun i=>if i=2 then .right else .stay⟩:=by
    rw [entry] <;> rfl
  obtain ⟨s1,h1,w1,e1⟩:=texHierarchyOrdinarySingleWriteStepMaterial T 2 c 1 (some true) _ r0
  have head10 : c1.heads 0=c.heads 0:=by
    change c1.heads 0=c.heads 0
    rw [h1 0]
    change c.heads 0+0=c.heads 0
    exact Int.add_zero _
  have head11 : c1.heads 1=c.heads 1:=by rw [h1 1];change c.heads 1+0=c.heads 1;exact Int.add_zero _
  have head12 : c1.heads 2=c.heads 2+1:=by rw [h1 2] <;> rfl
  have scan : c1.tape (0,c1.heads 0)=some b:=by rw [head10,e1 0 (by decide)];exact bit
  have r1 : T c1.state (texHierarchyOrdinaryScanMaterial c1)=
      ⟨2,fun i=>if i=2 then some b else texHierarchyOrdinaryScanMaterial c1 i,fun i=>if i=2 then .right else .stay⟩:=by
    change c1.state=1 at s1
    rw [s1]
    cases b <;> simp [T,texHierarchyPhysicalInputBlockWriteTableMaterial,texHierarchyOrdinaryScanMaterial,scan]
  obtain ⟨s2,h2,w2,e2⟩:=texHierarchyOrdinarySingleWriteStepMaterial T 2 c1 2 (some b) _ r1
  have head22 : c2.heads 2=c.heads 2+2:=by rw [h2 2,head12];change c.heads 2+1+1=c.heads 2+2;omega
  have r2 : T c2.state (texHierarchyOrdinaryScanMaterial c2)=
      ⟨3,fun i=>if i=2 then some false else texHierarchyOrdinaryScanMaterial c2 i,fun i=>if i=2 then .left else .stay⟩:=by
    rw [show c2.state=2 from s2] <;> rfl
  obtain ⟨s3,h3,w3,e3⟩:=texHierarchyOrdinarySingleWriteStepMaterial T 2 c2 3 (some false) _ r2
  have head32 : c3.heads 2=c.heads 2+1:=by
    have edge : c3.heads 2=c2.heads 2-1:=h3 2
    rw [edge,head22];omega
  have r3 : T c3.state (texHierarchyOrdinaryScanMaterial c3)=
      ⟨4,texHierarchyOrdinaryScanMaterial c3,fun i=>if i=2 then .left else .stay⟩:=by
    rw [show c3.state=3 from s3] <;> rfl
  have final : out=⟨4,fun i=>c3.heads i+((if i=2 then .left else .stay):TwoTapes.StagedDecoder.Motion).offset,c3.tape⟩:=
    texHierarchyOrdinaryEchoMoveStepMaterial T c3 4 _ r3
  have finalTape : out.tape=c3.tape:=congrArg (fun v=>v.tape) final
  have window (z : Int) : out.tape (2,z)=
    if z=c.heads 2+2 then some false else if z=c.heads 2+1 then some b
      else if z=c.heads 2 then some true else c.tape (2,z):=by
    rw [finalTape,w3 z,head22,w2 z,head12,w1 z]
  have hfinal : out.heads=c.heads:=by
    funext i
    have values : ∀ j:Fin 3,j=0∨j=1∨j=2:=by decide
    rcases values i with eq|eq|eq
    · subst i
      rw [final]
      change c3.heads 0+0=c.heads 0
      rw [h3 0]
      change c2.heads 0+0+0=c.heads 0
      rw [h2 0]
      change c1.heads 0+0+0+0=c.heads 0
      rw [head10];omega
    · subst i
      rw [final]
      change c3.heads 1+0=c.heads 1
      rw [h3 1]
      change c2.heads 1+0+0=c.heads 1
      rw [h2 1]
      change c1.heads 1+0+0+0=c.heads 1
      rw [head11];omega
    · subst i
      have edge : out.heads 2=c3.heads 2-1:=by rw [final] <;> rfl
      rw [edge,head32];omega
  refine ⟨congrArg (fun v=>v.state) final,hfinal,?_,?_,?_,?_⟩
  · unfold TexHierarchyPhysicalEncodedSymbolMaterial
    cases b with
    | false=>
      change (∀ i<1,out.tape (2,c.heads 2+Int.ofNat i)=some true) ∧ out.tape (2,c.heads 2+1)≠some true
      refine ⟨?_,?_⟩
      · intro i hi
        have eq : i=0:=by omega
        subst i
        have addr : c.heads 2+Int.ofNat 0=c.heads 2:=Int.add_zero _
        rw [addr,window,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left rfl]
      · rw [window,ite_eq_right (by omega),ite_eq_left rfl] <;> decide
    | true=>
      change (∀ i<2,out.tape (2,c.heads 2+Int.ofNat i)=some true) ∧ out.tape (2,c.heads 2+2)≠some true
      refine ⟨?_,?_⟩
      · intro i hi
        have eq : i=0∨i=1:=by omega
        rcases eq with rfl|rfl
        · have addr : c.heads 2+Int.ofNat 0=c.heads 2:=Int.add_zero _
          rw [addr,window,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left rfl]
        · change out.tape (2,c.heads 2+1)=some true
          rw [window,ite_eq_right (by omega),ite_eq_left rfl]
      · rw [window,ite_eq_left rfl] <;> decide
  · intro z hz
    rw [window,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  · intro i hi z
    rw [finalTape,e3 i hi z,e2 i hi z,e1 i hi z]
  · intro t ht impossible
    have casesT : t=0∨t=1∨t=2∨t=3:=by omega
    rcases casesT with rfl|rfl|rfl|rfl
    · exact (by decide : (0:Fin 5)≠4) (entry.symm.trans impossible)
    · exact (by decide : (1:Fin 5)≠4) (s1.symm.trans impossible)
    · exact (by decide : (2:Fin 5)≠4) (s2.symm.trans impossible)
    · exact (by decide : (3:Fin 5)≠4) (s3.symm.trans impossible)

end TwoTapes.Physical.Preparation
