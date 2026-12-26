module
public import WindowTexOriginalHierarchyPhysicalInputLengthLiftedMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryHomeChartMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryAppendMaterial
public import WindowTexOriginalHierarchyOrdinaryPhysicalPhaseFirstMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- Remove only the physical unary zero delimiter after a
real right seek. A generic clock constructor receives the
ordinary unary input 1^n with true blank beyond it, rather
than a preloaded count or the special binary-input encoding. -/
def texHierarchyPhysicalUnaryInputClearTableMaterial {p : Nat} (u : Fin p):
    TexHierarchyOrdinaryTableMaterial p (Fin 3) (Option Bool):=
  fun q xs=>
    if q=0 then
      if xs u=some true then ⟨0,xs,fun i=>if i=u then .right else .stay⟩
      else if xs u=some false then ⟨1,fun i=>if i=u then none else xs i,fun _=>.stay⟩
      else ⟨2,xs,fun _=>.stay⟩
    else ⟨q,xs,fun _=>.stay⟩

theorem texHierarchyPhysicalUnaryInputClearForwardMaterial {p : Nat} (u : Fin p) (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 3) (Option Bool)) (entry : c.state=0)
    (marks : ∀ i<n,c.tape (u,c.heads u+Int.ofNat i)=some true):
    let out:=texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnaryInputClearTableMaterial u)) n c
    out.state=0 ∧ out.heads u=c.heads u+Int.ofNat n ∧
    (∀ i,i≠u → out.heads i=c.heads i) ∧ out.tape=c.tape:=by
  induction n generalizing c with
  | zero=>exact ⟨entry,(Int.add_zero _).symm,fun _ _=>rfl,rfl⟩
  | succ n ih=>
    intro out
    let T:=texHierarchyPhysicalUnaryInputClearTableMaterial u
    let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) n c
    obtain ⟨mode,head,park,tape⟩:=ih c entry (fun i hi=>marks i (by omega))
    have read : mid.tape (u,mid.heads u)=some true:=by rw [head,tape];exact marks n (by omega)
    have row : T mid.state (texHierarchyOrdinaryScanMaterial mid)=
        ⟨0,texHierarchyOrdinaryScanMaterial mid,fun i=>if i=u then .right else .stay⟩:=by
      rw [mode]
      simp [T,texHierarchyPhysicalUnaryInputClearTableMaterial,texHierarchyOrdinaryScanMaterial,read]
    have actual : out=texHierarchyOrdinaryStepMaterial T mid:=texHierarchyPrimitiveRunLastStepMaterial _ n c
    have edge:=texHierarchyOrdinaryEchoMoveStepMaterial T mid _ _ row
    rw [actual,edge]
    refine ⟨rfl,?_,?_,tape⟩
    · change mid.heads u+((if u=u then .right else .stay):TwoTapes.StagedDecoder.Motion).offset=c.heads u+Int.ofNat (n+1)
      rw [ite_eq_left rfl,head]
      change c.heads u+Int.ofNat n+1=c.heads u+Int.ofNat (n+1)
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
      omega
    · intro i hi
      change mid.heads i+((if i=u then .right else .stay):TwoTapes.StagedDecoder.Motion).offset=c.heads i
      rw [ite_eq_right hi,park i hi]
      exact Int.add_zero _

theorem texHierarchyPhysicalUnaryInputClearMaterial {p : Nat} (u : Fin p) (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 3) (Option Bool)) (entry : c.state=0)
    (marks : ∀ i<n,c.tape (u,c.heads u+Int.ofNat i)=some true)
    (delimiter : c.tape (u,c.heads u+Int.ofNat n)=some false):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnaryInputClearTableMaterial u)) (n+1) c
    out.state=1 ∧ out.heads u=c.heads u+Int.ofNat n ∧ (∀ i,i≠u → out.heads i=c.heads i) ∧
    (∀ z,out.tape (u,z)=if z=c.heads u+Int.ofNat n then none else c.tape (u,z)) ∧
    (∀ i,i≠u → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<n+1,(texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnaryInputClearTableMaterial u)) t c).state≠1):=by
  intro out
  let T:=texHierarchyPhysicalUnaryInputClearTableMaterial u
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) n c
  obtain ⟨mode,head,park,tape⟩:=texHierarchyPhysicalUnaryInputClearForwardMaterial u n c entry marks
  have read : mid.tape (u,mid.heads u)=some false:=by rw [head,tape];exact delimiter
  have row : T mid.state (texHierarchyOrdinaryScanMaterial mid)=
      ⟨1,fun i=>if i=u then none else texHierarchyOrdinaryScanMaterial mid i,fun _=>.stay⟩:=by
    rw [mode]
    simp [T,texHierarchyPhysicalUnaryInputClearTableMaterial,texHierarchyOrdinaryScanMaterial,read]
  obtain ⟨done,heads,cell,echo⟩:=texHierarchyOrdinarySingleWriteStepMaterial T u mid 1 none _ row
  have actual : out=texHierarchyOrdinaryStepMaterial T mid:=texHierarchyPrimitiveRunLastStepMaterial _ n c
  rw [actual]
  refine ⟨done,?_,?_,?_,?_,?_⟩
  · rw [heads u];change mid.heads u+0=_;rw [Int.add_zero];exact head
  · intro i hi;rw [heads i];change mid.heads i+0=_;rw [Int.add_zero];exact park i hi
  · intro z;rw [cell z,head,tape]
  · intro i hi z;rw [echo i hi z,tape]
  · intro t ht impossible
    have prior:=(texHierarchyPhysicalUnaryInputClearForwardMaterial u t c entry (fun i hi=>marks i (by omega))).1
    exact (by decide : (0:Fin 3)≠1) (prior.symm.trans impossible)

def texHierarchyPhysicalUnaryInputHomeGateMaterial (q : Fin 3):Option (Fin 4):=
  if q=1 then some 0 else none

def texHierarchyPhysicalUnaryInputHomeTableMaterial {p : Nat} (u : Fin p):=
  texHierarchyOrdinaryPhaseTableMaterial (texHierarchyPhysicalUnaryInputClearTableMaterial u)
    (texHierarchyPhysicalUnaryHomeTableMaterial u) texHierarchyPhysicalUnaryInputHomeGateMaterial

/-- Actual whole unary input normalization from the measured
binary length author. No other tape changes and the actual
unary origin is restored. -/
theorem texHierarchyPhysicalUnaryInputHomeMaterial {p : Nat} (u : Fin p) (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 3) (Option Bool))
    (entry : c.state=0)
    (marks : ∀ i<n,c.tape (u,c.heads u+Int.ofNat i)=some true)
    (delimiter : c.tape (u,c.heads u+Int.ofNat n)=some false)
    (left : c.tape (u,c.heads u-1)=none):
    let paid:=n+1+1+(n+2)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnaryInputHomeTableMaterial u))
      paid (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    out.state=.inr 2 ∧ out.heads=c.heads ∧
    (∀ z,out.tape (u,z)=if z=c.heads u+Int.ofNat n then none else c.tape (u,z)) ∧
    (∀ i,i≠u → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnaryInputHomeTableMaterial u))
      t (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state≠.inr 2):=by
  intro paid out
  let T:=texHierarchyPhysicalUnaryInputClearTableMaterial u
  let U:=texHierarchyPhysicalUnaryHomeTableMaterial u
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (n+1) c
  obtain ⟨done,head,park,cell,echo,first⟩:=texHierarchyPhysicalUnaryInputClearMaterial u n c entry marks delimiter
  have early : ∀ t<n+1,texHierarchyPhysicalUnaryInputHomeGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=none:=by
    intro t ht;unfold texHierarchyPhysicalUnaryInputHomeGateMaterial;rw [ite_eq_right (first t ht)]
  have hit : texHierarchyPhysicalUnaryInputHomeGateMaterial mid.state=some 0:=by rw [show mid.state=1 from done];rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial p (Fin 4) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have newMarks : ∀ i<n,next.tape (u,c.heads u+Int.ofNat i)=some true:=by
    intro i hi
    have writeEq : next.tape (u,c.heads u+Int.ofNat i)=if c.heads u+Int.ofNat i=c.heads u+Int.ofNat n then none else c.tape (u,c.heads u+Int.ofNat i):=cell _
    have castlt : Int.ofNat i<Int.ofNat n:=Int.ofNat_lt.mpr hi
    rw [writeEq,ite_eq_right (by omega)]
    exact marks i hi
  have newLeft : next.tape (u,c.heads u-1)=none:=by
    have eq:=cell (c.heads u-1)
    have nonneg : 0≤Int.ofNat n:=by simp only [Int.ofNat_eq_natCast];omega
    rw [ite_eq_right (by omega)] at eq
    exact eq.trans left
  obtain ⟨term,restore,otherHeads,tape,rightFirst⟩:=texHierarchyPhysicalUnaryHomeChartMaterial u n (c.heads u)
    next rfl head newMarks newLeft
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (n+2) next
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr final:=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalUnaryInputHomeGateMaterial c (n+1) (n+2) 0 early hit
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [actual];exact congrArg Sum.inr term
  · rw [actual];funext i
    by_cases atU : i=u
    · subst i;exact restore
    · exact (otherHeads i atU).trans (park i atU)
  · intro z;rw [actual]
    exact (congrArg (fun x=>x (u,z)) tape).trans (cell z)
  · intro i hi z;rw [actual]
    exact (congrArg (fun x=>x (i,z)) tape).trans (echo i hi z)
  · intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalUnaryInputHomeGateMaterial c (n+1) (n+2) 0 early hit
      (fun st=>st=2) (fun j hj=>rightFirst j hj) t ht) ⟨2,impossible,rfl⟩

end TwoTapes.Physical.Preparation
