module
public import WindowTexOriginalHierarchyOrdinaryLanguageClassMaterial
public import WindowTexOriginalHierarchyOrdinaryFiniteMachineRecodeMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- A fixed relabelling of physical tape indices does not add
a row or movement. This puts the ordinary input tape at
canonical index zero before the actual tape reduction. -/
def texHierarchyOrdinaryTapeRecodeTableMaterial {p : Nat} {Q Γ : Type}
    (E : Fin p≃Fin p) (T : TexHierarchyOrdinaryTableMaterial p Q Γ):
    TexHierarchyOrdinaryTableMaterial p Q Γ:=
  fun q xs=>
    let row:=T q (fun i=>xs (E i))
    ⟨row.state,fun i=>row.write (E.symm i),fun i=>row.move (E.symm i)⟩

def texHierarchyOrdinaryTapeRecodeConfigurationMaterial {p : Nat} {Q Γ : Type}
    (E : Fin p≃Fin p) (c : TexHierarchyOrdinaryConfigurationMaterial p Q Γ):
    TexHierarchyOrdinaryConfigurationMaterial p Q Γ:=
  ⟨c.state,fun i=>c.heads (E.symm i),fun z=>c.tape (E.symm z.1,z.2)⟩

theorem texHierarchyOrdinaryTapeRecodeStepMaterial {p : Nat} {Q Γ : Type}
    (E : Fin p≃Fin p) (T : TexHierarchyOrdinaryTableMaterial p Q Γ)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Γ):
    texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryTapeRecodeTableMaterial E T)
      (texHierarchyOrdinaryTapeRecodeConfigurationMaterial E c)=
    texHierarchyOrdinaryTapeRecodeConfigurationMaterial E (texHierarchyOrdinaryStepMaterial T c):=by
  let row:=T c.state (texHierarchyOrdinaryScanMaterial c)
  have scan : (fun i=>texHierarchyOrdinaryScanMaterial (texHierarchyOrdinaryTapeRecodeConfigurationMaterial E c) (E i))=
      texHierarchyOrdinaryScanMaterial c:=by
    funext i
    change c.tape (E.symm (E i),c.heads (E.symm (E i)))=c.tape (i,c.heads i)
    rw [E.symm_apply_apply]
  have actual : texHierarchyOrdinaryTapeRecodeTableMaterial E T
      (texHierarchyOrdinaryTapeRecodeConfigurationMaterial E c).state
      (texHierarchyOrdinaryScanMaterial (texHierarchyOrdinaryTapeRecodeConfigurationMaterial E c))=
      ⟨row.state,fun i=>row.write (E.symm i),fun i=>row.move (E.symm i)⟩:=by
    unfold texHierarchyOrdinaryTapeRecodeTableMaterial
    rw [scan]
    rfl
  unfold texHierarchyOrdinaryStepMaterial
  rw [actual]
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · rfl
  · rfl

theorem texHierarchyOrdinaryTapeRecodeRunMaterial {p : Nat} {Q Γ : Type}
    (E : Fin p≃Fin p) (T : TexHierarchyOrdinaryTableMaterial p Q Γ)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Γ) (t : Nat):
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryTapeRecodeTableMaterial E T)) t
      (texHierarchyOrdinaryTapeRecodeConfigurationMaterial E c)=
    texHierarchyOrdinaryTapeRecodeConfigurationMaterial E
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c):=by
  induction t generalizing c with
  | zero=>rfl
  | succ t ih=>
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryTapeRecodeTableMaterial E T)) t
      (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryTapeRecodeTableMaterial E T)
        (texHierarchyOrdinaryTapeRecodeConfigurationMaterial E c))=_
    rw [texHierarchyOrdinaryTapeRecodeStepMaterial E T c,ih]
    rfl

/-- Exact canonical input index and explicit fixed finite
numeric machine for an arbitrary language decider. -/
def texHierarchyOrdinaryCanonicalInputIndexMaterial (D : TexHierarchyOrdinaryDeciderMaterial):Fin D.p:=
  ⟨0,Nat.zero_lt_of_lt D.input.isLt⟩

def texHierarchyOrdinaryCanonicalTapeEquivMaterial (D : TexHierarchyOrdinaryDeciderMaterial):Fin D.p≃Fin D.p:=
  Equiv.swap D.input (texHierarchyOrdinaryCanonicalInputIndexMaterial D)

def texHierarchyOrdinaryNumericTableMaterial (D : TexHierarchyOrdinaryDeciderMaterial):
    TexHierarchyOrdinaryTableMaterial D.p (Fin D.stateCode.width) (Fin D.symbolCode.width):=
  texHierarchyOrdinaryRecodeTableMaterial D.stateCode.equiv D.symbolCode.equiv
    (texHierarchyOrdinaryTapeRecodeTableMaterial (texHierarchyOrdinaryCanonicalTapeEquivMaterial D) D.table)

def texHierarchyOrdinaryNumericColdMaterial (D : TexHierarchyOrdinaryDeciderMaterial) (bits : List Bool):
    TexHierarchyOrdinaryConfigurationMaterial D.p (Fin D.stateCode.width) (Fin D.symbolCode.width):=
  ⟨D.stateCode.equiv D.entry,fun _=>0,fun z=>if z.1=texHierarchyOrdinaryCanonicalInputIndexMaterial D ∧ 0≤z.2 then
    match bits[z.2.toNat]? with
    | none=>D.symbolCode.equiv D.blank
    | some b=>if b then D.symbolCode.equiv D.one else D.symbolCode.equiv D.zero
    else D.symbolCode.equiv D.blank⟩

theorem texHierarchyOrdinaryNumericColdRecodeMaterial (D : TexHierarchyOrdinaryDeciderMaterial) (bits : List Bool):
    texHierarchyOrdinaryRecodeConfigurationMaterial D.stateCode.equiv D.symbolCode.equiv
      (texHierarchyOrdinaryTapeRecodeConfigurationMaterial (texHierarchyOrdinaryCanonicalTapeEquivMaterial D)
        (texHierarchyOrdinaryDeciderColdMaterial D bits))=texHierarchyOrdinaryNumericColdMaterial D bits:=by
  let E:=texHierarchyOrdinaryCanonicalTapeEquivMaterial D
  let z0:=texHierarchyOrdinaryCanonicalInputIndexMaterial D
  have e0 : E D.input=z0:=Equiv.swap_apply_left _ _
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · rfl
  · funext z
    rcases z with ⟨i,z⟩
    change D.symbolCode.equiv (if E.symm i=D.input∧0≤z then match bits[z.toNat]? with
      | none=>D.blank
      | some b=>if b then D.one else D.zero
      else D.blank)=if i=z0∧0≤z then match bits[z.toNat]? with
        | none=>D.symbolCode.equiv D.blank
        | some b=>if b then D.symbolCode.equiv D.one else D.symbolCode.equiv D.zero
        else D.symbolCode.equiv D.blank
    have iff : E.symm i=D.input ↔ i=z0:=by
      constructor
      · intro h
        have h' :=congrArg E h
        rw [E.apply_symm_apply,e0] at h'
        exact h'
      · intro h
        rw [←e0] at h
        rw [h,E.symm_apply_apply]
    by_cases here : i=z0∧0≤z
    · have near : E.symm i=D.input∧0≤z:=⟨iff.mpr here.1,here.2⟩
      rw [ite_eq_left near,ite_eq_left here]
      cases bits[z.toNat]? with
      | none=>rfl
      | some b=>cases b <;> rfl
    · have near : ¬(E.symm i=D.input∧0≤z):=fun h=>here ⟨iff.mp h.1,h.2⟩
      rw [ite_eq_right near,ite_eq_right here]

theorem texHierarchyOrdinaryNumericRunMaterial (D : TexHierarchyOrdinaryDeciderMaterial) (bits : List Bool) (t : Nat):
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryNumericTableMaterial D)) t
      (texHierarchyOrdinaryNumericColdMaterial D bits)=
    texHierarchyOrdinaryRecodeConfigurationMaterial D.stateCode.equiv D.symbolCode.equiv
      (texHierarchyOrdinaryTapeRecodeConfigurationMaterial (texHierarchyOrdinaryCanonicalTapeEquivMaterial D)
        (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial D.table) t
          (texHierarchyOrdinaryDeciderColdMaterial D bits))):=by
  unfold texHierarchyOrdinaryNumericTableMaterial
  rw [←texHierarchyOrdinaryNumericColdRecodeMaterial D bits,texHierarchyOrdinaryRecodeRunMaterial,
    texHierarchyOrdinaryTapeRecodeRunMaterial]

theorem texHierarchyOrdinaryNumericFirstHaltMaterial (D : TexHierarchyOrdinaryDeciderMaterial) (bits : List Bool) (t : Nat) (b : Bool)
    (first : TexHierarchyOrdinaryFirstHaltMaterial D bits t b):
    (∀ i<t,D.answer (D.stateCode.equiv.symm (texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryNumericTableMaterial D)) i (texHierarchyOrdinaryNumericColdMaterial D bits)).state)=none) ∧
    D.answer (D.stateCode.equiv.symm (texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryNumericTableMaterial D)) t (texHierarchyOrdinaryNumericColdMaterial D bits)).state)=some b:=by
  refine ⟨?_,?_⟩
  · intro i hi
    rw [texHierarchyOrdinaryNumericRunMaterial D bits i]
    change D.answer (D.stateCode.equiv.symm (D.stateCode.equiv
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial D.table) i (texHierarchyOrdinaryDeciderColdMaterial D bits)).state))=none
    rw [D.stateCode.equiv.symm_apply_apply]
    exact first.1 i hi
  · rw [texHierarchyOrdinaryNumericRunMaterial D bits t]
    change D.answer (D.stateCode.equiv.symm (D.stateCode.equiv
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial D.table) t (texHierarchyOrdinaryDeciderColdMaterial D bits)).state))=some b
    rw [D.stateCode.equiv.symm_apply_apply]
    exact first.2

end TwoTapes.Physical.Preparation
