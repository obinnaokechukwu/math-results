module
public import WindowTexOriginalHierarchyPhysicalRigDescriptionValidatedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalRigLoadPaidMaterial (a n : Nat):Nat :=
  (n*(4+1+(2*a+2)+1)+1)+1+(1+(n*(1+(2*a+2)+1)+1))

/-- The actual attained descriptor-validation cut is mounted
onto the real fixed fourteen-tape whole-source loader. The
same original input is copied into actual encoded work tape
9 and its head restored, while every other physical tape
is unchanged across the entire completed load. -/
theorem texHierarchyPhysicalRigInputLoadedMaterial (a : Nat) (room : 3≤a) (bits : List Bool)
    (c : TexHierarchyOrdinaryConfigurationMaterial 14 TexHierarchyPhysicalRigDescriptionValidatedControlMaterial (Option Bool))
    (cut : Nat)
    (first : ∀ t<cut,(texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigDescriptionValidatedTableMaterial) t c).state≠.inr (.inr 2))
    (done : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigDescriptionValidatedTableMaterial) cut c).state=.inr (.inr 2))
    (source : let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigDescriptionValidatedTableMaterial) cut c
      ; ∀ i,(hi:i<bits.length) → mid.tape (12,mid.heads 12+Int.ofNat i)=some bits[i])
    (delimiter : let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigDescriptionValidatedTableMaterial) cut c
      ; mid.tape (12,mid.heads 12+Int.ofNat bits.length)=none)
    (home : let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigDescriptionValidatedTableMaterial) cut c
      ; mid.tape (12,mid.heads 12-1)=none)
    (width : let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigDescriptionValidatedTableMaterial) cut c
      ; TexHierarchyPhysicalUnaryOperandMaterial mid 11 (mid.heads 11) a)
    (cold : let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigDescriptionValidatedTableMaterial) cut c
      ; ∀ z,mid.tape (9,z)=none):
    let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigDescriptionValidatedTableMaterial) cut c
    let loadPaid:=texHierarchyPhysicalRigLoadPaidMaterial a bits.length
    let paid:=cut+1+loadPaid
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigInputLoadedTableMaterial)
      paid (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    out.state=.inr (.inr (.inl 2)) ∧ out.heads=mid.heads ∧
    TexHierarchyPhysicalEncodedTapeMaterial (a:=a) (fun z=>out.tape (9,z)) (mid.heads 9)
      (texHierarchyOrdinaryBinaryInputAtMaterial (⟨0,by omega⟩:Fin a) ⟨1,by omega⟩ ⟨2,by omega⟩ bits) ∧
    (∀ i,i≠9 → ∀ z,out.tape (i,z)=mid.tape (i,z)) ∧
    (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigInputLoadedTableMaterial)
      t (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state≠.inr (.inr (.inl 2))):=by
  intro mid loadPaid paid out
  let A:=texHierarchyPhysicalRigDescriptionValidatedTableMaterial
  let B:=texHierarchyPhysicalRigLoaderBankMaterial
  let P:=texHierarchyPhysicalRigLoaderPutMaterial
  let G:=texHierarchyPhysicalRigLoaderGetMaterial
  have early : ∀ t<cut,texHierarchyPhysicalRigValidateGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial A) t c).state=none:=by
    intro t ht
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial A) t c).state
    have absent : st≠.inr (.inr 2):=first t ht
    change texHierarchyPhysicalRigValidateGateMaterial st=none
    cases eq : st with
    | inl _=>rfl
    | inr rest=>
      cases rest with
      | inl _=>rfl
      | inr j=>
        have neq : j≠2:=by intro same;exact absent (by rw [eq,same])
        simp [texHierarchyPhysicalRigValidateGateMaterial,neq]
  have hit : texHierarchyPhysicalRigValidateGateMaterial mid.state=some (.inl (.inl (.inl 0))):=by
    rw [show mid.state=.inr (.inr 2) from done]; rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 14 (TexHierarchyPhysicalInputBlockControlMaterial⊕Unit) (Option Bool):=
    ⟨.inl (.inl 0),mid.heads,mid.tape⟩
  let small:=texHierarchyPhysicalIndexedProjectMaterial P next
  obtain ⟨term,heads,word,echo,rightFirst⟩:=texHierarchyPhysicalInputLoaderReadyMaterial a room bits small rfl source delimiter home width cold
  let seed : TexHierarchyOrdinaryConfigurationMaterial 14 TexHierarchyPhysicalRigLoaderControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl next
  let localSeed : TexHierarchyOrdinaryConfigurationMaterial 3 TexHierarchyPhysicalRigLoaderControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl small
  have seedEq : texHierarchyPhysicalIndexedProjectMaterial P seed=localSeed:=rfl
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial B) loadPaid seed
  obtain ⟨proj,parked,held⟩:=texHierarchyPhysicalIndexedLiftRunMaterial P G texHierarchyPhysicalRigLoaderChartMaterial
    texHierarchyPhysicalInputLoaderReadyTableMaterial seed loadPaid
  rw [seedEq] at proj
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr final:=
    texHierarchyOrdinaryPhaseMeasuredMaterial A B texHierarchyPhysicalRigValidateGateMaterial c cut loadPaid (.inl (.inl (.inl 0))) early hit
  have finalHeads : out.heads=mid.heads:=by
    funext i
    by_cases sourceI : i=12
    · subst i;rw [actual];exact (congrArg (fun x=>x.heads 0) proj).trans (congrFun heads 0)
    · by_cases widthI : i=11
      · subst i;rw [actual];exact (congrArg (fun x=>x.heads 1) proj).trans (congrFun heads 1)
      · by_cases workI : i=9
        · subst i;rw [actual];exact (congrArg (fun x=>x.heads 2) proj).trans (congrFun heads 2)
        · rw [actual]
          exact parked i (by simp [G,texHierarchyPhysicalRigLoaderGetMaterial,sourceI,widthI,workI])
  refine ⟨?_,finalHeads,?_,?_,?_⟩
  · rw [actual];exact congrArg Sum.inr ((congrArg (fun x=>x.state) proj).trans term)
  · have eq : (fun z=>out.tape (9,z))=(fun z=>(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputLoaderReadyTableMaterial) loadPaid localSeed).tape (2,z)):=by
      funext z;rw [actual];exact congrArg (fun x=>x.tape (2,z)) proj
    rw [eq];exact word
  · intro i hi z
    by_cases sourceI : i=12
    · subst i;rw [actual];exact (congrArg (fun x=>x.tape (0,z)) proj).trans (echo 0 (by decide) z)
    · by_cases widthI : i=11
      · subst i;rw [actual];exact (congrArg (fun x=>x.tape (1,z)) proj).trans (echo 1 (by decide) z)
      · rw [actual]
        exact held i (by simp [G,texHierarchyPhysicalRigLoaderGetMaterial,sourceI,widthI,hi]) z
  · intro t ht impossible
    have noRight : ∀ j<loadPaid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial B) j seed).state≠.inr (.inl 2):=by
      intro j hj bad
      have old:=(texHierarchyPhysicalIndexedLiftRunMaterial P G texHierarchyPhysicalRigLoaderChartMaterial
        texHierarchyPhysicalInputLoaderReadyTableMaterial seed j).1
      rw [seedEq] at old
      exact rightFirst j hj ((congrArg (fun x=>x.state) old).symm.trans bad)
    exact (texHierarchyOrdinaryPhaseFirstMaterial A B texHierarchyPhysicalRigValidateGateMaterial c cut loadPaid (.inl (.inl (.inl 0)))
      early hit (fun st=>st=.inr (.inl 2)) (fun j hj=>noRight j hj) t ht) ⟨.inr (.inl 2),impossible,rfl⟩

end TwoTapes.Physical.Preparation
