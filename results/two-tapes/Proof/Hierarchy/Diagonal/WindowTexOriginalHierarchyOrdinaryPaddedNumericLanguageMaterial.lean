module
public import WindowTexOriginalHierarchyOrdinaryNumericLanguageMaterial
public import WindowTexOriginalHierarchyPhysicalPrefixLiftMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- A genuine ordinary decider has a positive tape and
controller count and at least three numeric tape symbols
(blank and both distinct input bits). Adding one parked
physical tape gives the manuscript's k≥2 convention. -/
theorem texHierarchyOrdinaryNumericDimensionsMaterial (D : TexHierarchyOrdinaryDeciderMaterial):
    2≤D.p+1 ∧ 0<D.stateCode.width ∧ 3≤D.symbolCode.width:=by
  have pPos:=Nat.zero_lt_of_lt D.input.isLt
  have qPos:=Nat.zero_lt_of_lt (D.stateCode.equiv D.entry).isLt
  have Z:=(D.symbolCode.equiv D.zero).isLt
  have O:=(D.symbolCode.equiv D.one).isLt
  have B:=(D.symbolCode.equiv D.blank).isLt
  have zo : (D.symbolCode.equiv D.zero).val≠(D.symbolCode.equiv D.one).val:=by
    intro eq;exact D.zeroNeOne (D.symbolCode.equiv.injective (Fin.ext eq))
  have bz : (D.symbolCode.equiv D.blank).val≠(D.symbolCode.equiv D.zero).val:=by
    intro eq;exact D.blankNeZero (D.symbolCode.equiv.injective (Fin.ext eq))
  have bo : (D.symbolCode.equiv D.blank).val≠(D.symbolCode.equiv D.one).val:=by
    intro eq;exact D.blankNeOne (D.symbolCode.equiv.injective (Fin.ext eq))
  refine ⟨by omega,qPos,?_⟩
  omega

def texHierarchyOrdinaryPaddedNumericTableMaterial (D : TexHierarchyOrdinaryDeciderMaterial):
    TexHierarchyOrdinaryTableMaterial (D.p+1) (Fin D.stateCode.width) (Fin D.symbolCode.width):=
  texHierarchyPhysicalPrefixLiftTableMaterial (r:=1) (texHierarchyOrdinaryNumericTableMaterial D)

def texHierarchyOrdinaryPaddedNumericColdMaterial (D : TexHierarchyOrdinaryDeciderMaterial) (bits : List Bool):
    TexHierarchyOrdinaryConfigurationMaterial (D.p+1) (Fin D.stateCode.width) (Fin D.symbolCode.width):=
  ⟨D.stateCode.equiv D.entry,fun _=>0,fun z=>if z.1.val=0∧0≤z.2 then
    match bits[z.2.toNat]? with
    | none=>D.symbolCode.equiv D.blank
    | some b=>if b then D.symbolCode.equiv D.one else D.symbolCode.equiv D.zero
    else D.symbolCode.equiv D.blank⟩

theorem texHierarchyOrdinaryPaddedNumericColdProjectMaterial (D : TexHierarchyOrdinaryDeciderMaterial) (bits : List Bool):
    texHierarchyPhysicalPrefixProjectMaterial (p:=D.p) (r:=1) (texHierarchyOrdinaryPaddedNumericColdMaterial D bits)=
      texHierarchyOrdinaryNumericColdMaterial D bits:=by
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · rfl
  · funext z
    rcases z with ⟨i,z⟩
    have zero : i.val=0 ↔ i=texHierarchyOrdinaryCanonicalInputIndexMaterial D:=by
      constructor
      · intro eq;exact Fin.ext eq
      · intro eq;rw [eq];rfl
    change (if i.val=0∧0≤z then _ else D.symbolCode.equiv D.blank)=
      if i=texHierarchyOrdinaryCanonicalInputIndexMaterial D∧0≤z then _ else D.symbolCode.equiv D.blank
    by_cases here : i=texHierarchyOrdinaryCanonicalInputIndexMaterial D∧0≤z
    · have near : i.val=0∧0≤z:=⟨zero.mpr here.1,here.2⟩
      rw [ite_eq_left near,ite_eq_left here]
      change (match bits[z.toNat]? with
        | none=>D.symbolCode.equiv D.blank
        | some b=>if b then D.symbolCode.equiv D.one else D.symbolCode.equiv D.zero)=
        (match bits[z.toNat]? with
        | none=>D.symbolCode.equiv D.blank
        | some b=>if b then D.symbolCode.equiv D.one else D.symbolCode.equiv D.zero)
      cases bits[z.toNat]? <;> rfl
    · have near : ¬(i.val=0∧0≤z):=fun h=>here ⟨zero.mp h.1,h.2⟩
      rw [ite_eq_right near,ite_eq_right here]

theorem texHierarchyOrdinaryPaddedNumericFirstHaltMaterial (D : TexHierarchyOrdinaryDeciderMaterial)
    (bits : List Bool) (t : Nat) (b : Bool) (first : TexHierarchyOrdinaryFirstHaltMaterial D bits t b):
    (∀ i<t,D.answer (D.stateCode.equiv.symm (texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPaddedNumericTableMaterial D)) i
        (texHierarchyOrdinaryPaddedNumericColdMaterial D bits)).state)=none) ∧
    D.answer (D.stateCode.equiv.symm (texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPaddedNumericTableMaterial D)) t
        (texHierarchyOrdinaryPaddedNumericColdMaterial D bits)).state)=some b:=by
  have projection : ∀ j,texHierarchyPhysicalPrefixProjectMaterial (p:=D.p) (r:=1)
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPaddedNumericTableMaterial D))
        j (texHierarchyOrdinaryPaddedNumericColdMaterial D bits))=
      texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryNumericTableMaterial D)) j
        (texHierarchyOrdinaryNumericColdMaterial D bits):=by
    intro j
    have h:=(texHierarchyPhysicalPrefixLiftRunMaterial (r:=1) (texHierarchyOrdinaryNumericTableMaterial D)
      (texHierarchyOrdinaryPaddedNumericColdMaterial D bits) j).1
    rw [texHierarchyOrdinaryPaddedNumericColdProjectMaterial] at h
    exact h
  have numeric:=texHierarchyOrdinaryNumericFirstHaltMaterial D bits t b first
  refine ⟨?_,?_⟩
  · intro j hi
    have same:=congrArg (fun x=>D.answer (D.stateCode.equiv.symm x.state)) (projection j)
    exact same.trans (numeric.1 j hi)
  · have same:=congrArg (fun x=>D.answer (D.stateCode.equiv.symm x.state)) (projection t)
    exact same.trans numeric.2

end TwoTapes.Physical.Preparation
