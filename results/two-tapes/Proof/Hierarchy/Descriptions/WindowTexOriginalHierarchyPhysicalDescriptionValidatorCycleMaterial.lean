module
public import WindowTexOriginalHierarchyPhysicalDescriptionValidatorFieldMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- One actual validated table field, including both true
dispatch seams and a physical success-only index advance.
No final verdict is reached inside a valid field cycle. -/
theorem texHierarchyPhysicalDescriptionValidatorCycleMaterial (a v : Nat) (j : Fin 8)
    (bounded : texHierarchyDescriptionFieldBoundedMaterial j=true → v<a)
    (motion : texHierarchyDescriptionFieldMotionMaterial j=true → v≤2)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 TexHierarchyPhysicalDescriptionValidatorControlMaterial (Option Bool))
    (entry : c.state=.inl j)
    (marks : ∀ i<v,c.tape (0,c.heads 0+Int.ofNat i)=some true)
    (delimiter : c.tape (0,c.heads 0+Int.ofNat v)=some false)
    (width : TexHierarchyPhysicalUnaryOperandMaterial c 1 (c.heads 1) a):
    let paid:=texHierarchyPhysicalDescriptionValidatorFieldPaidMaterial j v
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionValidatorTableMaterial) paid c
    out.state=.inl (texHierarchyDescriptionFieldNextMaterial j) ∧ out.heads 0=c.heads 0+Int.ofNat v+1 ∧
    out.heads 1=c.heads 1 ∧ out.tape=c.tape ∧
    (∀ t<paid,∀ b,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionValidatorTableMaterial) t c).state≠.inr (.inr (.inr b))):=by
  intro paid out
  let T:=texHierarchyPhysicalDescriptionValidatorTableMaterial
  have notBlank : texHierarchyOrdinaryScanMaterial c 0≠none:=by
    change c.tape (0,c.heads 0)≠none
    by_cases empty : v=0
    · have d : c.tape (0,c.heads 0)=some false:=by simpa [empty] using delimiter
      rw [d];decide
    · have m : c.tape (0,c.heads 0)=some true:=by simpa using marks 0 (by omega)
      rw [m];decide
  by_cases kind : texHierarchyDescriptionFieldBoundedMaterial j=true
  · let seed : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 4) (Option Bool):=⟨0,c.heads,c.tape⟩
    let retag : Fin 4 → TexHierarchyPhysicalDescriptionValidatorControlMaterial:=fun q=>.inr (.inl (j,q))
    have row : T c.state (texHierarchyOrdinaryScanMaterial c)=
        ⟨retag 0,texHierarchyOrdinaryScanMaterial c,fun _=>.stay⟩:=by
      rw [entry]
      simp [T,texHierarchyPhysicalDescriptionValidatorTableMaterial,notBlank,kind,retag]
    have launch : texHierarchyOrdinaryStepMaterial T c=texHierarchyOrdinaryRetagMaterial retag seed:=
      texHierarchyOrdinaryEchoRetagStepMaterial T c _ row
    let cut:=2*v+2
    let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionBoundedFieldTableMaterial) cut seed
    obtain ⟨done,h0,h1,tape,_first⟩:=texHierarchyPhysicalDescriptionBoundedFieldMaterial a v (bounded kind) seed rfl marks delimiter width
    have live:=texHierarchyPhysicalDescriptionBoundedFieldLiveMaterial a v (bounded kind) seed rfl marks delimiter width
    have run:=texHierarchyPhysicalDescriptionValidatorBoundedPrefixMaterial j cut seed live
    let next:=texHierarchyOrdinaryRetagMaterial retag mid
    have stop : T next.state (texHierarchyOrdinaryScanMaterial next)=
        ⟨.inl (texHierarchyDescriptionFieldNextMaterial j),texHierarchyOrdinaryScanMaterial next,fun _=>.stay⟩:=by
      rw [show next.state=retag 2 from congrArg retag done]
      rfl
    have clock : paid=1+cut+1:=by unfold paid texHierarchyPhysicalDescriptionValidatorFieldPaidMaterial;rw [ite_eq_left kind]
    have actual : out={next with state:=.inl (texHierarchyDescriptionFieldNextMaterial j)}:=by
      unfold out
      rw [clock,texHierarchyPrimitiveRunAppendMaterial (texHierarchyOrdinaryStepMaterial T) (1+cut) 1 c,
        texHierarchyPrimitiveRunAppendMaterial (texHierarchyOrdinaryStepMaterial T) 1 cut c]
      change texHierarchyOrdinaryStepMaterial T (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) cut
        (texHierarchyOrdinaryStepMaterial T c))=_
      rw [launch,run]
      exact texHierarchyOrdinaryEchoRetagStepMaterial T next _ stop
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [actual]
    · rw [actual];exact h0
    · rw [actual];exact h1
    · rw [actual];exact tape
    · intro t ht b bad
      cases t with
      | zero=>exact Sum.inl_ne_inr (entry.symm.trans bad)
      | succ i=>
        have lower : i≤cut:=by rw [clock] at ht;omega
        change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) i (texHierarchyOrdinaryStepMaterial T c)).state=.inr (.inr (.inr b)) at bad
        rw [launch,texHierarchyPhysicalDescriptionValidatorBoundedPrefixMaterial j i seed
          (fun k hk=>live k (Nat.lt_of_lt_of_le hk lower))] at bad
        exact Sum.inl_ne_inr (Sum.inr.inj bad)
  · let seed : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 5) (Option Bool):=⟨0,c.heads,c.tape⟩
    let retag : Fin 5 → TexHierarchyPhysicalDescriptionValidatorControlMaterial:=fun q=>.inr (.inr (.inl (j,q)))
    have row : T c.state (texHierarchyOrdinaryScanMaterial c)=
        ⟨retag 0,texHierarchyOrdinaryScanMaterial c,fun _=>.stay⟩:=by
      rw [entry]
      simp [T,texHierarchyPhysicalDescriptionValidatorTableMaterial,notBlank,kind,retag]
    have launch : texHierarchyOrdinaryStepMaterial T c=texHierarchyOrdinaryRetagMaterial retag seed:=
      texHierarchyOrdinaryEchoRetagStepMaterial T c _ row
    let cut:=v+1
    let U:=texHierarchyPhysicalDescriptionPlainFieldTableMaterial (texHierarchyDescriptionFieldMotionMaterial j)
    let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) cut seed
    obtain ⟨done,h0,h1,tape,_first⟩:=texHierarchyPhysicalDescriptionPlainFieldMaterial
      (texHierarchyDescriptionFieldMotionMaterial j) v motion seed rfl marks delimiter
    have live : ∀ i<cut,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) i seed).state.val<3:=by
      intro i hi
      have small : i≤v:=by dsimp [cut] at hi;omega
      exact (texHierarchyPhysicalDescriptionPlainFieldForwardMaterial (texHierarchyDescriptionFieldMotionMaterial j) i seed (by change 0<3;omega)
        (fun h=>by have room:=motion h;change 0+i≤2;omega)
        (fun k hk=>marks k (Nat.lt_of_lt_of_le hk small))).1
    have run:=texHierarchyPhysicalDescriptionValidatorPlainPrefixMaterial j cut seed live
    let next:=texHierarchyOrdinaryRetagMaterial retag mid
    have stop : T next.state (texHierarchyOrdinaryScanMaterial next)=
        ⟨.inl (texHierarchyDescriptionFieldNextMaterial j),texHierarchyOrdinaryScanMaterial next,fun _=>.stay⟩:=by
      rw [show next.state=retag 3 from congrArg retag done]
      rfl
    have clock : paid=1+cut+1:=by unfold paid texHierarchyPhysicalDescriptionValidatorFieldPaidMaterial;rw [ite_eq_right kind]
    have actual : out={next with state:=.inl (texHierarchyDescriptionFieldNextMaterial j)}:=by
      unfold out
      rw [clock,texHierarchyPrimitiveRunAppendMaterial (texHierarchyOrdinaryStepMaterial T) (1+cut) 1 c,
        texHierarchyPrimitiveRunAppendMaterial (texHierarchyOrdinaryStepMaterial T) 1 cut c]
      change texHierarchyOrdinaryStepMaterial T (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) cut
        (texHierarchyOrdinaryStepMaterial T c))=_
      rw [launch,run]
      exact texHierarchyOrdinaryEchoRetagStepMaterial T next _ stop
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [actual]
    · rw [actual];exact h0
    · rw [actual];exact h1
    · rw [actual];exact tape
    · intro t ht b bad
      cases t with
      | zero=>exact Sum.inl_ne_inr (entry.symm.trans bad)
      | succ i=>
        have lower : i≤cut:=by rw [clock] at ht;omega
        change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) i (texHierarchyOrdinaryStepMaterial T c)).state=.inr (.inr (.inr b)) at bad
        rw [launch,texHierarchyPhysicalDescriptionValidatorPlainPrefixMaterial j i seed
          (fun k hk=>live k (Nat.lt_of_lt_of_le hk lower))] at bad
        exact Sum.inl_ne_inr (Sum.inr.inj (Sum.inr.inj bad))

end TwoTapes.Physical.Preparation
