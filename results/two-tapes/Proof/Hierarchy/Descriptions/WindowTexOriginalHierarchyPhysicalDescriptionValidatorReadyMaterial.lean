module
public import WindowTexOriginalHierarchyPhysicalDescriptionMinimumWidthMaterial
public import WindowTexOriginalHierarchyPhysicalTypedDescriptionValidationMaterial
public import WindowTexOriginalHierarchyPhysicalDescriptionHomeMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalDescriptionValidateInitialGateMaterial (q : Fin 8):
    Option TexHierarchyPhysicalDescriptionValidatorControlMaterial :=
  if q=6 then some (.inl 0) else none

def texHierarchyPhysicalDescriptionValidateTableMaterial :
    TexHierarchyOrdinaryTableMaterial 2 (Fin 8⊕TexHierarchyPhysicalDescriptionValidatorControlMaterial) (Option Bool):=
  texHierarchyOrdinaryPhaseTableMaterial texHierarchyPhysicalDescriptionMinimumWidthTableMaterial
    texHierarchyPhysicalDescriptionValidatorTableMaterial texHierarchyPhysicalDescriptionValidateInitialGateMaterial

def texHierarchyPhysicalDescriptionValidateHomeGateMaterial (q : Fin 8⊕TexHierarchyPhysicalDescriptionValidatorControlMaterial):Option (Fin 3):=
  match q with
  | .inr (.inr (.inr (.inr true)))=>some 0
  | _=>none

def texHierarchyPhysicalDescriptionValidatorReadyTableMaterial :
    TexHierarchyOrdinaryTableMaterial 2 ((Fin 8⊕TexHierarchyPhysicalDescriptionValidatorControlMaterial)⊕Fin 3) (Option Bool):=
  texHierarchyOrdinaryPhaseTableMaterial texHierarchyPhysicalDescriptionValidateTableMaterial
    (texHierarchyPhysicalDescriptionHomeTableMaterial (0:Fin 2)) texHierarchyPhysicalDescriptionValidateHomeGateMaterial

/-- Actual complete valid field roster and the last real blank
produce a physical validation verdict. Invalid terminal states
never unlock the success-only restoring bank. -/
theorem texHierarchyPhysicalDescriptionValidatorTerminalMaterial (a : Nat) (fields : List Nat)
    (valid : TexHierarchyPhysicalValidatedFieldsMaterial a 0 fields)
    (boundary : texHierarchyDescriptionValidatorFieldsNextMaterial 0 fields=0)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 TexHierarchyPhysicalDescriptionValidatorControlMaterial (Option Bool))
    (entry : c.state=.inl 0)
    (chart : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>c.tape (0,z)) (c.heads 0) fields)
    (width : TexHierarchyPhysicalUnaryOperandMaterial c 1 (c.heads 1) a)
    (blank : c.tape (0,c.heads 0+Int.ofNat (texHierarchyUnaryFieldsLengthMaterial fields))=none):
    let paid:=texHierarchyDescriptionValidatorFieldsPaidMaterial 0 fields+1
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionValidatorTableMaterial) paid c
    out.state=.inr (.inr (.inr true)) ∧
    out.heads 0=c.heads 0+Int.ofNat (texHierarchyUnaryFieldsLengthMaterial fields) ∧
    out.heads 1=c.heads 1 ∧ out.tape=c.tape ∧
    (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionValidatorTableMaterial) t c).state≠.inr (.inr (.inr true))):=by
  intro paid out
  let T:=texHierarchyPhysicalDescriptionValidatorTableMaterial
  let cut:=texHierarchyDescriptionValidatorFieldsPaidMaterial 0 fields
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) cut c
  obtain ⟨done,h0,h1,echo,first⟩:=texHierarchyPhysicalDescriptionValidatorFieldsMaterial a fields 0 valid c entry chart width
  have mode : mid.state=.inl 0:=done.trans (congrArg Sum.inl boundary)
  have endMark : mid.tape (0,mid.heads 0)=none:=by rw [h0,echo];exact blank
  have row : T mid.state (texHierarchyOrdinaryScanMaterial mid)=
      ⟨.inr (.inr (.inr true)),texHierarchyOrdinaryScanMaterial mid,fun _=>.stay⟩:=by
    rw [mode]
    simp [T,texHierarchyPhysicalDescriptionValidatorTableMaterial,texHierarchyOrdinaryScanMaterial,endMark]
  have actual : out={mid with state:=.inr (.inr (.inr true))}:=by
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (cut+1) c=_
    rw [texHierarchyPrimitiveRunLastStepMaterial]
    exact texHierarchyOrdinaryEchoRetagStepMaterial T mid _ row
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [actual]
  · rw [actual];exact h0
  · rw [actual];exact h1
  · rw [actual];exact echo
  · intro t ht bad
    by_cases before : t<cut
    · exact first t before true bad
    · have eq : t=cut:=by dsimp [paid] at ht;omega
      rw [eq] at bad
      exact Sum.inl_ne_inr (mode.symm.trans bad)

/-- Full actual physical validation of the typed description:
minimum width, exact all fields and final blank, then
actual descriptor head restore. The explicit fixed
finite check rejects out-of-range symbols/motions, truncated
fields, and a partial row. -/
theorem texHierarchyPhysicalDescriptionValidatorReadyMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)) (room : 3≤a)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 8) (Option Bool)) (entry : c.state=0)
    (chart : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>c.tape (0,z)) (c.heads 0)
      (texHierarchyLabeledRowsFieldsMaterial (texHierarchyLabeledTableRowsMaterial T)))
    (width : TexHierarchyPhysicalUnaryOperandMaterial c 1 (c.heads 1) a)
    (blank : c.tape (0,c.heads 0+Int.ofNat (texHierarchyUnaryFieldsLengthMaterial
      (texHierarchyLabeledRowsFieldsMaterial (texHierarchyLabeledTableRowsMaterial T))))=none)
    (home : c.tape (0,c.heads 0-1)=none):
    let fields:=texHierarchyLabeledRowsFieldsMaterial (texHierarchyLabeledTableRowsMaterial T)
    let fieldPaid:=texHierarchyDescriptionValidatorFieldsPaidMaterial 0 fields+1
    let cut:=6+1+fieldPaid
    let paid:=cut+1+(texHierarchyUnaryFieldsLengthMaterial fields+2)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionValidatorReadyTableMaterial)
      paid (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))
    out.state=.inr 2 ∧ out.heads=c.heads ∧ out.tape=c.tape ∧
    (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionValidatorReadyTableMaterial)
      t (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))).state≠.inr 2):=by
  intro fields fieldPaid cut paid out
  let A:=texHierarchyPhysicalDescriptionMinimumWidthTableMaterial
  let B:=texHierarchyPhysicalDescriptionValidatorTableMaterial
  let C:=texHierarchyPhysicalDescriptionHomeTableMaterial (0:Fin 2)
  let M:=texHierarchyPhysicalDescriptionValidateTableMaterial
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial A) 6 c
  obtain ⟨done,heads,echo,first⟩:=texHierarchyPhysicalDescriptionMinimumWidthMaterial a room c entry width
  have early : ∀ t<6,texHierarchyPhysicalDescriptionValidateInitialGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial A) t c).state=none:=by
    intro t ht
    unfold texHierarchyPhysicalDescriptionValidateInitialGateMaterial
    rw [ite_eq_right (first t ht)]
  have hit : texHierarchyPhysicalDescriptionValidateInitialGateMaterial mid.state=some (.inl 0):=by rw [show mid.state=6 from done];rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 2 TexHierarchyPhysicalDescriptionValidatorControlMaterial (Option Bool):=⟨.inl 0,mid.heads,mid.tape⟩
  have nextHeads : next.heads=c.heads:=heads
  have nextTape : next.tape=c.tape:=echo
  have nextChart : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>next.tape (0,z)) (next.heads 0) fields:=by
    rw [nextHeads,nextTape];exact chart
  have nextWidth : TexHierarchyPhysicalUnaryOperandMaterial next 1 (next.heads 1) a:=by
    rw [nextHeads]
    unfold TexHierarchyPhysicalUnaryOperandMaterial at width ⊢
    rw [nextTape];exact width
  have nextBlank : next.tape (0,next.heads 0+Int.ofNat (texHierarchyUnaryFieldsLengthMaterial fields))=none:=by rw [nextHeads,nextTape];exact blank
  obtain ⟨valid,boundary⟩:=texHierarchyPhysicalTypedDescriptionRowsValidMaterial T
  obtain ⟨term,h0,h1,tape,secondFirst⟩:=texHierarchyPhysicalDescriptionValidatorTerminalMaterial a fields valid boundary next rfl nextChart nextWidth nextBlank
  let seed : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 8⊕TexHierarchyPhysicalDescriptionValidatorControlMaterial) (Option Bool):=texHierarchyOrdinaryRetagMaterial Sum.inl c
  let endCheck:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M) cut seed
  let checkOut:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial B) fieldPaid next
  have checkActual : endCheck=texHierarchyOrdinaryRetagMaterial Sum.inr checkOut:=
    texHierarchyOrdinaryPhaseMeasuredMaterial A B texHierarchyPhysicalDescriptionValidateInitialGateMaterial c 6 fieldPaid (.inl 0) early hit
  have checkFirst : ∀ t<cut,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M) t seed).state≠.inr (.inr (.inr (.inr true))):=by
    intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial A B texHierarchyPhysicalDescriptionValidateInitialGateMaterial c 6 fieldPaid (.inl 0) early hit
      (fun st=>st=.inr (.inr (.inr true))) (fun j hj=>secondFirst j hj) t ht) ⟨.inr (.inr (.inr true)),impossible,rfl⟩
  have gateEarly : ∀ t<cut,texHierarchyPhysicalDescriptionValidateHomeGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M) t seed).state=none:=by
    intro t ht
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M) t seed).state
    have absent : st≠.inr (.inr (.inr (.inr true))):=checkFirst t ht
    change texHierarchyPhysicalDescriptionValidateHomeGateMaterial st=none
    cases eq : st with
    | inl _=>rfl
    | inr x=>
      cases x with
      | inl _=>rfl
      | inr x=>
        cases x with
        | inl _=>rfl
        | inr x=>
          cases x with
          | inl _=>rfl
          | inr b=>
            cases b with
            | false=>rfl
            | true=>exact False.elim (absent eq)
  have gateHit : texHierarchyPhysicalDescriptionValidateHomeGateMaterial endCheck.state=some 0:=by
    rw [checkActual]
    have state : checkOut.state=.inr (.inr (.inr true)):=term
    change texHierarchyPhysicalDescriptionValidateHomeGateMaterial (.inr checkOut.state)=_
    rw [state];rfl
  let finalSeed : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 3) (Option Bool):=⟨0,endCheck.heads,endCheck.tape⟩
  have finalHead0 : finalSeed.heads 0=c.heads 0+Int.ofNat (texHierarchyUnaryFieldsLengthMaterial fields):=by
    change endCheck.heads 0=_
    rw [checkActual]
    exact h0.trans (congrArg (fun x=>x+Int.ofNat (texHierarchyUnaryFieldsLengthMaterial fields)) (congrFun nextHeads 0))
  have finalHead1 : finalSeed.heads 1=c.heads 1:=by
    change endCheck.heads 1=_
    rw [checkActual]
    exact h1.trans (congrFun nextHeads 1)
  have finalTape : finalSeed.tape=c.tape:=by
    change endCheck.tape=_
    rw [checkActual];exact tape.trans nextTape
  have nonblank : ∀ i<texHierarchyUnaryFieldsLengthMaterial fields,
      finalSeed.tape (0,c.heads 0+Int.ofNat i)≠none:=by
    intro i hi
    rw [finalTape]
    exact texHierarchyUnaryFieldsNonblankMaterial _ _ _ chart i hi
  have finalHome : finalSeed.tape (0,c.heads 0-1)=none:=by rw [finalTape];exact home
  obtain ⟨reached,lastHead,park,held,finalFirst⟩:=texHierarchyPhysicalDescriptionHomeMaterial (0:Fin 2)
    (texHierarchyUnaryFieldsLengthMaterial fields) (c.heads 0) finalSeed rfl finalHead0 nonblank finalHome
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial C) (texHierarchyUnaryFieldsLengthMaterial fields+2) finalSeed
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr final:=
    texHierarchyOrdinaryPhaseMeasuredMaterial M C texHierarchyPhysicalDescriptionValidateHomeGateMaterial seed cut
      (texHierarchyUnaryFieldsLengthMaterial fields+2) 0 gateEarly gateHit
  rw [actual]
  refine ⟨congrArg Sum.inr reached,?_,held.trans finalTape,?_⟩
  · funext i
    have values : ∀ j:Fin 2,j=0∨j=1:=by decide
    rcases values i with rfl|rfl
    · exact lastHead
    · exact (park 1 (by decide)).trans finalHead1
  · intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial M C texHierarchyPhysicalDescriptionValidateHomeGateMaterial seed cut
      (texHierarchyUnaryFieldsLengthMaterial fields+2) 0 gateEarly gateHit
      (fun st=>st=2) (fun j hj=>finalFirst j hj) t ht) ⟨2,impossible,rfl⟩

end TwoTapes.Physical.Preparation
