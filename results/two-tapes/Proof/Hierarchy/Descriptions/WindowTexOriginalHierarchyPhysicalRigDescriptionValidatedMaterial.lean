module
public import WindowTexOriginalHierarchyPhysicalInterpreterRigMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalRigDescriptionPaidMaterial (a m : Nat):Nat :=
  (m+1+1+(m+2)+1+(2*m+2)+1+(2*m+1+2))+1+(a+1+1+(a+2)+1+2)

def texHierarchyPhysicalRigValidationPaidMaterial (fields : List Nat):Nat :=
  6+1+(texHierarchyDescriptionValidatorFieldsPaidMaterial 0 fields+1)+1+(texHierarchyUnaryFieldsLengthMaterial fields+2)

/-- Real fixed-rig description parse and validation on the
same attained physical copy of the canonical typed table.
The original input, unit width ruler, table chart, and
untouched interpreter work tapes are all exported together. -/
theorem texHierarchyPhysicalRigDescriptionValidatedMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)) (room : 3≤a)
    (c : TexHierarchyOrdinaryConfigurationMaterial 14 (Fin 3) (Option Bool)) (entry : c.state=0)
    (prefixMarks : ∀ i<a+1+(texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T)).length,
      c.tape (12,c.heads 12+Int.ofNat i)=some true)
    (prefixEnd : c.tape (12,c.heads 12+Int.ofNat (a+1+(texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T)).length))=some false)
    (headerMarks : ∀ i<a,c.tape (12,c.heads 12+Int.ofNat (a+1+(texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T)).length+1)+Int.ofNat i)=some true)
    (headerEnd : c.tape (12,c.heads 12+Int.ofNat (a+1+(texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T)).length+1)+Int.ofNat a)=some false)
    (payloadRead : ∀ i,(hi:i<(texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T)).length) →
      c.tape (12,c.heads 12+Int.ofNat (a+1+(texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T)).length+1)+Int.ofNat (a+1+i))=
        some (texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T))[i])
    (homeInput : c.tape (12,c.heads 12-1)=none) (homeCount : c.tape (13,c.heads 13-1)=none)
    (homeWidth : c.tape (11,c.heads 11-1)=none):
    let payload:=texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T)
    let fields:=texHierarchyLabeledRowsFieldsMaterial (texHierarchyLabeledTableRowsMaterial T)
    let m:=a+1+payload.length
    let cut:=texHierarchyPhysicalRigDescriptionPaidMaterial a m
    let validation:=texHierarchyPhysicalRigValidationPaidMaterial fields
    let paid:=cut+1+validation
    let seed : TexHierarchyOrdinaryConfigurationMaterial 14 TexHierarchyPhysicalRigDescriptionControlMaterial (Option Bool):=
      texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl
        (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c)))
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigDescriptionValidatedTableMaterial)
      paid (texHierarchyOrdinaryRetagMaterial Sum.inl seed)
    out.state=.inr (.inr 2) ∧ out.heads 12=c.heads 12 ∧ out.heads 0=c.heads 0+Int.ofNat (a+1) ∧ out.heads 11=c.heads 11 ∧
    TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>out.tape (0,z)) (out.heads 0) fields ∧
    out.tape (0,out.heads 0-1)=none ∧ TexHierarchyPhysicalUnaryOperandMaterial out 11 (out.heads 11) a ∧
    (∀ z,out.tape (12,z)=c.tape (12,z)) ∧
    (∀ i,1≤i.val → i.val≤10 → out.heads i=c.heads i) ∧
    (∀ i,1≤i.val → i.val≤10 → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigDescriptionValidatedTableMaterial)
      t (texHierarchyOrdinaryRetagMaterial Sum.inl seed)).state≠.inr (.inr 2)):=by
  intro payload fields m cut validation paid seed out
  let P:=texHierarchyPhysicalRigDescriptionPutMaterial
  let G:=texHierarchyPhysicalRigDescriptionGetMaterial
  let H:=texHierarchyPhysicalRigValidatorPutMaterial
  let I:=texHierarchyPhysicalRigValidatorGetMaterial
  let A:=texHierarchyPhysicalRigDescriptionBankMaterial
  let B:=texHierarchyPhysicalRigValidateBankMaterial
  let small:=texHierarchyPhysicalIndexedProjectMaterial P c
  let smallSeed : TexHierarchyOrdinaryConfigurationMaterial 4 TexHierarchyPhysicalRigDescriptionControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl small)))
  have smallEq : texHierarchyPhysicalIndexedProjectMaterial P seed=smallSeed:=rfl
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial A) cut seed
  obtain ⟨term,h0,h2,h3,loaded,blank,home,unary,source,first⟩:=
    texHierarchyPhysicalDescriptionReadyMaterial a payload small entry prefixMarks prefixEnd headerMarks headerEnd payloadRead homeInput homeCount homeWidth
  obtain ⟨proj,park,echo⟩:=texHierarchyPhysicalIndexedLiftRunMaterial P G texHierarchyPhysicalRigDescriptionChartMaterial
    texHierarchyPhysicalDescriptionReadyTableMaterial seed cut
  rw [smallEq] at proj
  have mid0 : mid.heads 0=c.heads 0+Int.ofNat (a+1):=(congrArg (fun x=>x.heads 2) proj).trans h2
  have mid11 : mid.heads 11=c.heads 11:=(congrArg (fun x=>x.heads 3) proj).trans h3
  have mid12 : mid.heads 12=c.heads 12:=(congrArg (fun x=>x.heads 0) proj).trans h0
  have localDesc : ∀ i<payload.length,mid.tape (0,mid.heads 0+Int.ofNat i)=payload[i]?:=by
    intro i hi
    have eq:=congrArg (fun x=>x.tape (2,x.heads 2+Int.ofNat i)) proj
    exact eq.trans (loaded i hi)
  have descEnd : mid.tape (0,mid.heads 0+Int.ofNat payload.length)=none:=
    (congrArg (fun x=>x.tape (2,x.heads 2+Int.ofNat payload.length)) proj).trans blank
  have descHome : mid.tape (0,mid.heads 0-1)=none:=(congrArg (fun x=>x.tape (2,x.heads 2-1)) proj).trans home
  have midWidth : TexHierarchyPhysicalUnaryOperandMaterial mid 11 (mid.heads 11) a:=by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      exact (congrArg (fun x=>x.tape (3,x.heads 3+Int.ofNat i)) proj).trans (unary.1 i hi)
    · exact (congrArg (fun x=>x.tape (3,x.heads 3+Int.ofNat a)) proj).trans unary.2.1
    · exact (congrArg (fun x=>x.tape (3,x.heads 3-1)) proj).trans unary.2.2
  have midSource (z : Int) : mid.tape (12,z)=c.tape (12,z):=(congrArg (fun x=>x.tape (0,z)) proj).trans (source z)
  have early : ∀ t<cut,texHierarchyPhysicalRigDescriptionGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial A) t seed).state=none:=by
    intro t ht
    have before:=(texHierarchyPhysicalIndexedLiftRunMaterial P G texHierarchyPhysicalRigDescriptionChartMaterial
      texHierarchyPhysicalDescriptionReadyTableMaterial seed t).1
    rw [smallEq] at before
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial A) t seed).state
    have absent : st≠.inr (.inr 2):=fun impossible=>first t ht ((congrArg (fun x=>x.state) before).symm.trans impossible)
    change texHierarchyPhysicalRigDescriptionGateMaterial st=none
    cases eq : st with
    | inl _=>rfl
    | inr rest=>
      cases rest with
      | inl _=>rfl
      | inr j=>
        have neq : j≠2:=by intro same;exact absent (by rw [eq,same])
        simp [texHierarchyPhysicalRigDescriptionGateMaterial,neq]
  have hit : texHierarchyPhysicalRigDescriptionGateMaterial mid.state=some (.inl (.inl 0)):=by
    rw [show mid.state=.inr (.inr 2) from (congrArg (fun x=>x.state) proj).trans term]; rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 14 (Fin 8) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  let validSmall:=texHierarchyPhysicalIndexedProjectMaterial H next
  have descChart : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>mid.tape (0,z)) (mid.heads 0) fields:=
    texHierarchyPhysicalLabeledRowsChartMaterial (texHierarchyLabeledTableRowsMaterial T) _ _ localDesc
  have encodedLength : payload.length=texHierarchyUnaryFieldsLengthMaterial fields:=by
    dsimp [payload,fields]
    rw [←texHierarchyLabeledRowsFieldsEncodeMaterial]
    exact texHierarchyUnaryFieldsEncodedLengthMaterial _
  have endSmall : validSmall.tape (0,validSmall.heads 0+Int.ofNat (texHierarchyUnaryFieldsLengthMaterial fields))=none:=by
    change mid.tape (0,mid.heads 0+Int.ofNat (texHierarchyUnaryFieldsLengthMaterial fields))=none
    rw [←encodedLength];exact descEnd
  obtain ⟨endMode,keepHeads,keepTape,rightFirst⟩:=texHierarchyPhysicalDescriptionValidatorReadyMaterial T room validSmall rfl
    descChart midWidth endSmall descHome
  let validSeed : TexHierarchyOrdinaryConfigurationMaterial 14 TexHierarchyPhysicalRigValidateControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl next)
  let localSeed : TexHierarchyOrdinaryConfigurationMaterial 2 TexHierarchyPhysicalRigValidateControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl validSmall)
  have validEq : texHierarchyPhysicalIndexedProjectMaterial H validSeed=localSeed:=rfl
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial B) validation validSeed
  obtain ⟨validProj,validPark,validEcho⟩:=texHierarchyPhysicalIndexedLiftRunMaterial H I texHierarchyPhysicalRigValidatorChartMaterial
    texHierarchyPhysicalDescriptionValidatorReadyTableMaterial validSeed validation
  rw [validEq] at validProj
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr final:=
    texHierarchyOrdinaryPhaseMeasuredMaterial A B texHierarchyPhysicalRigDescriptionGateMaterial seed cut validation (.inl (.inl 0)) early hit
  have final0 : out.heads 0=mid.heads 0:=by
    rw [actual];exact (congrArg (fun x=>x.heads 0) validProj).trans (congrFun keepHeads 0)
  have final11 : out.heads 11=mid.heads 11:=by
    rw [actual];exact (congrArg (fun x=>x.heads 1) validProj).trans (congrFun keepHeads 1)
  have finalDesc (z : Int) : out.tape (0,z)=mid.tape (0,z):=by
    rw [actual];exact (congrArg (fun x=>x.tape (0,z)) validProj).trans (congrArg (fun tape=>tape (0,z)) keepTape)
  have finalWidth (z : Int) : out.tape (11,z)=mid.tape (11,z):=by
    rw [actual];exact (congrArg (fun x=>x.tape (1,z)) validProj).trans (congrArg (fun tape=>tape (1,z)) keepTape)
  have scratchDesc (i : Fin 14) (lo : 1≤i.val) (hi : i.val≤10):G i=none:=by
    have ne0 : i≠0:=by intro eq;subst i;omega
    have ne11 : i≠11:=by intro eq;subst i;omega
    have ne12 : i≠12:=by intro eq;subst i;omega
    have ne13 : i≠13:=by intro eq;subst i;omega
    simp [G,texHierarchyPhysicalRigDescriptionGetMaterial,ne0,ne11,ne12,ne13]
  have scratchValid (i : Fin 14) (lo : 1≤i.val) (hi : i.val≤10):I i=none:=by
    have ne0 : i≠0:=by intro eq;subst i;omega
    have ne11 : i≠11:=by intro eq;subst i;omega
    simp [I,texHierarchyPhysicalRigValidatorGetMaterial,ne0,ne11]
  refine ⟨?_,?_,final0.trans mid0,final11.trans mid11,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [actual];exact congrArg Sum.inr ((congrArg (fun x=>x.state) validProj).trans endMode)
  · rw [actual];exact (validPark 12 (by decide)).trans mid12
  · rw [final0]
    have eq : (fun z=>out.tape (0,z))=(fun z=>mid.tape (0,z)):=funext finalDesc
    rw [eq];exact descChart
  · rw [final0,finalDesc];exact descHome
  · rw [final11]
    refine ⟨?_,?_,?_⟩
    · intro i hi;rw [finalWidth];exact midWidth.1 i hi
    · rw [finalWidth];exact midWidth.2.1
    · rw [finalWidth];exact midWidth.2.2
  · intro z;rw [actual];exact (validEcho 12 (by decide) z).trans (midSource z)
  · intro i lo hi
    rw [actual]
    exact (validPark i (scratchValid i lo hi)).trans (park i (scratchDesc i lo hi))
  · intro i lo hi z
    rw [actual]
    exact (validEcho i (scratchValid i lo hi) z).trans (echo i (scratchDesc i lo hi) z)
  · intro t ht impossible
    have noRight : ∀ j<validation,
        (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial B) j validSeed).state≠.inr 2:=by
      intro j hj bad
      have pr:=(texHierarchyPhysicalIndexedLiftRunMaterial H I texHierarchyPhysicalRigValidatorChartMaterial
        texHierarchyPhysicalDescriptionValidatorReadyTableMaterial validSeed j).1
      rw [validEq] at pr
      exact rightFirst j hj ((congrArg (fun x=>x.state) pr).symm.trans bad)
    exact (texHierarchyOrdinaryPhaseFirstMaterial A B texHierarchyPhysicalRigDescriptionGateMaterial seed cut validation (.inl (.inl 0))
      early hit (fun st=>st=.inr 2) (fun j hj=>noRight j hj) t ht) ⟨.inr 2,impossible,rfl⟩

end TwoTapes.Physical.Preparation
