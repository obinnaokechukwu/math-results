module
public import WindowTexOriginalHierarchyPhysicalRigUniversalRunMaterial
public import WindowTexOriginalHierarchyPhysicalCanonicalPrefixInputMaterial
public import WindowTexOriginalHierarchyPhysicalCanonicalStrictHaltMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyOriginalColdOrdinaryConfigurationMaterial {q a : Nat} (M : TexHierarchyTwoTapeMachineMaterial q a) (bits : List Bool):
    TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a):=
  ⟨M.start,fun _=>0,fun z=>if z.1=0 then texHierarchyOrdinaryBinaryInputAtMaterial M.blank M.inputZero M.inputOne bits z.2 else M.blank⟩

theorem texHierarchyCanonicalColdInputEqMaterial {q a : Nat} (M : TexHierarchyTwoTapeMachineMaterial q a) (bits : List Bool):
    let x:=texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits
    let encoded:=texHierarchyCanonicalConfigurationMaterial M x
    texHierarchyPhysicalCanonicalColdConfigurationMaterial (q+3) (a+3) (by omega) (by omega) bits=
      ⟨2,encoded.heads,encoded.tape⟩:=by
  intro x encoded
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · rfl
  · have blank : texHierarchyCanonicalSymbolMaterial M M.blank=0:=by simp [texHierarchyCanonicalSymbolMaterial]
    have zero : texHierarchyCanonicalSymbolMaterial M M.inputZero=1:=by
      simp [texHierarchyCanonicalSymbolMaterial,M.blankZero.symm]
    have one : texHierarchyCanonicalSymbolMaterial M M.inputOne=2:=by
      simp [texHierarchyCanonicalSymbolMaterial,M.blankOne.symm,M.zeroOne.symm]
    funext z
    change (if z.1=0 then texHierarchyOrdinaryBinaryInputAtMaterial
      (⟨0,by omega⟩:Fin (a+3)) ⟨1,by omega⟩ ⟨2,by omega⟩ bits z.2 else ⟨0,by omega⟩)=
      texHierarchyCanonicalSymbolMaterial M (if z.1=0 then
        texHierarchyOrdinaryBinaryInputAtMaterial M.blank M.inputZero M.inputOne bits z.2 else M.blank)
    by_cases atInput : z.1=0
    · rw [ite_eq_left atInput,ite_eq_left atInput]
      unfold texHierarchyOrdinaryBinaryInputAtMaterial
      by_cases nonneg : 0≤z.2
      · rw [ite_eq_left nonneg,ite_eq_left nonneg]
        cases read : bits[z.2.toNat]? with
        | none=>exact blank.symm
        | some b=>cases b <;> first | exact zero.symm | exact one.symm
      · rw [ite_eq_right nonneg,ite_eq_right nonneg]
        exact blank.symm
    · rw [ite_eq_right atInput,ite_eq_right atInput]
      exact blank.symm

/-- Actual entire physical universal interpreter from its
cold binary input. The finite typed original machine's
true first answer on ALL x is reached by the literal
same fixed rig after real prefix parse, validation, work
loading, and actual finite-row simulation. -/
theorem texHierarchyPhysicalCanonicalColdRigRunMaterial {q a : Nat}
    (M : TexHierarchyTwoTapeMachineMaterial q a) (bits suffix : List Bool)
    (prefixEq : bits=List.replicate (texHierarchyCanonicalPhysicalDescriptionMaterial M).length true++false::
      texHierarchyCanonicalPhysicalDescriptionMaterial M++suffix)
    (c : TexHierarchyOrdinaryConfigurationMaterial 14 (Fin 3) (Option Bool)) (entry : c.state=0)
    (loaded : ∀ i<bits.length,c.tape (12,c.heads 12+Int.ofNat i)=bits[i]?)
    (sourceEnd : c.tape (12,c.heads 12+Int.ofNat bits.length)=none)
    (sourceHome : c.tape (12,c.heads 12-1)=none)
    (cold : ∀ i,i≠12 → ∀ z,c.tape (i,z)=none)
    (t : Nat) (b : Bool)
    (first : ∀ i<t,M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) i
      (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=none)
    (answer : M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) t
      (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=some b):
    let T:=texHierarchyCanonicalMachineTableMaterial M
    let payload:=texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T)
    let fields:=texHierarchyLabeledRowsFieldsMaterial (texHierarchyLabeledTableRowsMaterial T)
    let m:=a+3+1+payload.length
    let setup:=texHierarchyPhysicalRigSetupPaidMaterial (a+3) m bits.length fields
    let x:=texHierarchyPhysicalCanonicalColdConfigurationMaterial (q+3) (a+3) (by omega) (by omega) bits
    let runPaid:=texHierarchyPhysicalHaltAwareRunPaidMaterial T (t+2) x
    let paid:=setup+1+runPaid
    let descSeed : TexHierarchyOrdinaryConfigurationMaterial 14 TexHierarchyPhysicalRigDescriptionControlMaterial (Option Bool):=
      texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl
        (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c)))
    let initSeed : TexHierarchyOrdinaryConfigurationMaterial 14 TexHierarchyPhysicalRigInitializeControlMaterial (Option Bool):=
      texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl descSeed))
    let seed:=texHierarchyOrdinaryRetagMaterial (Sum.inl : TexHierarchyPhysicalRigInitializeControlMaterial → TexHierarchyPhysicalRigUniversalControlMaterial) initSeed
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigUniversalTableMaterial) paid seed
    texHierarchyPhysicalRigUniversalAnswerMaterial out.state=some b ∧
    (∀ i<paid,texHierarchyPhysicalRigUniversalAnswerMaterial (texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigUniversalTableMaterial) i seed).state=none) ∧
    paid≤setup+1+((texHierarchyPhysicalInterpreterCostCapMaterial T+3)*(t+2)+2):=by
  intro T payload fields m setup x runPaid paid descSeed initSeed seed out
  have desc : texHierarchyCanonicalPhysicalDescriptionMaterial M=List.replicate (a+3) true++false::payload:=by
    unfold texHierarchyCanonicalPhysicalDescriptionMaterial
    simp only [texHierarchyDescriptionFieldsEncodeMaterial,List.append_assoc,List.cons_append,List.nil_append,payload,T]
  have size : (texHierarchyCanonicalPhysicalDescriptionMaterial M).length=m:=by
    rw [desc]
    simp only [List.length_append,List.length_replicate,List.length_cons]
    dsimp [m];omega
  have oldPrefix : bits=List.replicate m true++false::(List.replicate (a+3) true++false::payload)++suffix:=by
    rw [prefixEq,size,desc]
  obtain ⟨prefixMarks,prefixEnd,headerMarks,headerEnd,payloadRead⟩:=texHierarchyPhysicalCanonicalPrefixInputMaterial
    (a+3) payload suffix (fun z=>c.tape (12,z)) (c.heads 12) bits oldPrefix loaded
  have source : ∀ i,(hi:i<bits.length) → c.tape (12,c.heads 12+Int.ofNat i)=some bits[i]:=by
    intro i hi
    exact (loaded i hi).trans (List.getElem?_eq_getElem hi)
  obtain ⟨base,done,frame,initFirst⟩:=texHierarchyPhysicalRigActualInitializationMaterial T (by omega) (by omega) bits c entry
    source sourceEnd sourceHome cold prefixMarks prefixEnd headerMarks headerEnd payloadRead
  let old:=texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits
  obtain ⟨live,halt⟩:=texHierarchyCanonicalStrictAnswerMaterial M t old rfl first b answer
  have initialEq : x=⟨2,(texHierarchyCanonicalConfigurationMaterial M old).heads,(texHierarchyCanonicalConfigurationMaterial M old).tape⟩:=
    texHierarchyCanonicalColdInputEqMaterial M bits
  have actualLive : ∀ i<t+2,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) i x).state.val≥2:=by
    rw [initialEq];exact live
  have actualHalt : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (t+2) x).state=(if b then 1 else 0):=by
    rw [initialEq];exact halt
  have terminal : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (t+2) x).state.val<2:=by
    rw [actualHalt]
    cases b
    · change 0<2;omega
    · change 1<2;omega
  have result : decide ((texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (t+2) x).state.val=1)=b:=by
    rw [actualHalt];cases b <;> rfl
  obtain ⟨actual,earlier,bill⟩:=texHierarchyPhysicalRigUniversalRunMaterial T (by omega) (by omega) bits initSeed setup base
    initFirst done frame (t+2) actualLive terminal
  exact ⟨actual.trans (congrArg some result),earlier,bill⟩

end TwoTapes.Physical.Preparation
