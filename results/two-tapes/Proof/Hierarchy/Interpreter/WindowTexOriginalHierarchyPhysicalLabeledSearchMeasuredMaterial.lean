module
public import WindowTexOriginalHierarchyPhysicalLabeledSearchFieldsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual finite scan cost sums the paid key comparisons,
two seams and five-field skips only on rejected rows. Matching
stops before the payload. -/
def texHierarchyPhysicalLabeledSearchPaidMaterial (key : TexHierarchyLabeledKeyMaterial):
    List TexHierarchyLabeledRowMaterial→Nat
  | []=>0
  | row::tail=>
    let keyPaid:=texHierarchyPhysicalLabeledKeyPaidMaterial row.1.1 key.1 row.1.2.1 key.2.1 row.1.2.2 key.2.2
    if row.1=key then keyPaid
    else keyPaid+1+texHierarchyUnaryFieldsLengthMaterial row.2+1+texHierarchyPhysicalLabeledSearchPaidMaterial key tail

def texHierarchyPhysicalLabeledSearchOffsetMaterial (key : TexHierarchyLabeledKeyMaterial):
    List TexHierarchyLabeledRowMaterial→Nat
  | []=>0
  | row::tail=>
    if row.1=key then texHierarchyUnaryFieldsLengthMaterial [row.1.1,row.1.2.1,row.1.2.2]
    else texHierarchyUnaryFieldsLengthMaterial (texHierarchyLabeledRowFieldsMaterial row)+
      texHierarchyPhysicalLabeledSearchOffsetMaterial key tail

/-- One same fixed ordinary four-tape sequential table scan.
The sole input requirement is the physically loaded field
chart and a genuinely present logical row. Every rejected row
is crossed by actual key comparisons, actual payload strokes
and the actual stationary reset. The matching physical state
first points to the correct payload, with every scratch head
restored and all physical tape addresses held. -/
theorem texHierarchyPhysicalLabeledSearchMeasuredMaterial
    (rows : List TexHierarchyLabeledRowMaterial) (m0 m1 m2 : Nat) (payload : List Nat)
    (lookup : texHierarchyLabeledLookupMaterial (m0,m1,m2) rows=some payload)
    (five : ∀ row∈rows,row.2.length=5)
    (c : TexHierarchyOrdinaryConfigurationMaterial 4 TexHierarchyPhysicalKeyCarryControlMaterial (Option Bool))
    (mode : c.state=(true,.inl 0))
    (loaded : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>c.tape (0,z)) (c.heads 0) (texHierarchyLabeledRowsFieldsMaterial rows))
    (key0 : ∀ j<m0,c.tape (1,c.heads 1+Int.ofNat j)=some true)
    (end0 : c.tape (1,c.heads 1+Int.ofNat m0)=some false) (home0 : c.tape (1,c.heads 1-1)=none)
    (key1 : ∀ j<m1,c.tape (2,c.heads 2+Int.ofNat j)=some true)
    (end1 : c.tape (2,c.heads 2+Int.ofNat m1)=some false) (home1 : c.tape (2,c.heads 2-1)=none)
    (key2 : ∀ j<m2,c.tape (3,c.heads 3+Int.ofNat j)=some true)
    (end2 : c.tape (3,c.heads 3+Int.ofNat m2)=some false) (home2 : c.tape (3,c.heads 3-1)=none):
    let paid:=texHierarchyPhysicalLabeledSearchPaidMaterial (m0,m1,m2) rows
    let seed:=texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchLoopTableMaterial) paid seed
    out.state=.inl (.inr (.inr (true,.inr (true,2)))) ∧
    out.heads 0=c.heads 0+Int.ofNat (texHierarchyPhysicalLabeledSearchOffsetMaterial (m0,m1,m2) rows) ∧
    (∀ i,i≠0 → out.heads i=c.heads i) ∧ out.tape=c.tape :=by
  induction rows generalizing c with
  | nil=>simp [texHierarchyLabeledLookupMaterial] at lookup
  | cons row tail ih=>
    intro paid seed out
    rcases row with ⟨⟨n0,n1,n2⟩,fields⟩
    let key : TexHierarchyLabeledKeyMaterial:=(m0,m1,m2)
    let current : TexHierarchyLabeledRowMaterial:=((n0,n1,n2),fields)
    let labelsList:=[n0,n1,n2]
    let keyPaid:=texHierarchyPhysicalLabeledKeyPaidMaterial n0 m0 n1 m1 n2 m2
    have rowFive : fields.length=5:=five current List.mem_cons_self
    have tailFive : ∀ row∈tail,row.2.length=5:=fun row member=>five row (List.mem_cons_of_mem current member)
    change TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>c.tape (0,z)) (c.heads 0)
      ((labelsList++fields)++texHierarchyLabeledRowsFieldsMaterial tail) at loaded
    obtain ⟨rowChart,tailChart⟩:=(texHierarchyUnaryFieldsChartAppendMaterial
      (fun z=>c.tape (0,z)) (c.heads 0) (labelsList++fields) (texHierarchyLabeledRowsFieldsMaterial tail)).mp loaded
    obtain ⟨labels,payloadChart⟩:=(texHierarchyUnaryFieldsChartAppendMaterial
      (fun z=>c.tape (0,z)) (c.heads 0) labelsList fields).mp rowChart
    have labelAddress : c.heads 0+Int.ofNat n0+1+Int.ofNat n1+1+Int.ofNat n2+1=
        c.heads 0+Int.ofNat (texHierarchyUnaryFieldsLengthMaterial labelsList):=by
      simp only [labelsList,texHierarchyUnaryFieldsLengthMaterial,Int.ofNat_eq_natCast,Int.natCast_add,
        Int.natCast_one,Nat.add_zero]
      omega
    by_cases matched : current.1=key
    · obtain ⟨same,done,head,parked,echo,early,_gate⟩:=texHierarchyPhysicalLabeledSearchRowCompareMaterial
        n0 m0 n1 m1 n2 m2 c mode labels key0 end0 home0 key1 end1 home1 key2 end2 home2
      let T:=texHierarchyPhysicalThreeKeyTableMaterial (0:Fin 4) 1 2 3
      let U:=texHierarchyPhysicalPayloadSkipTableMaterial (0:Fin 4)
      let rawSeed : TexHierarchyOrdinaryConfigurationMaterial 4 TexHierarchyPhysicalThreeKeyControlMaterial (Option Bool):=
        texHierarchyOrdinaryRetagMaterial Sum.inl c
      have noReset : ∀ t<keyPaid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchRowTableMaterial) t seed).state≠.inr 5:=by
        intro t ht
        have prior:=texHierarchyOrdinaryPhaseLeftRunMaterial T U texHierarchyPhysicalLabeledSearchRowGateMaterial rawSeed t
          (fun j hj=>early j (Nat.lt_trans hj ht))
        change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPhaseTableMaterial T U texHierarchyPhysicalLabeledSearchRowGateMaterial)) t
          (texHierarchyOrdinaryRetagMaterial Sum.inl rawSeed)).state≠.inr 5
        rw [prior]
        exact Sum.inl_ne_inr
      have actual : out=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchRowTableMaterial) keyPaid seed:=by
        have clock : paid=keyPaid:=by
          change texHierarchyPhysicalLabeledSearchPaidMaterial key (current::tail)=keyPaid
          rw [texHierarchyPhysicalLabeledSearchPaidMaterial,ite_eq_left matched]
        unfold out
        rw [clock]
        exact texHierarchyPhysicalLabeledSearchLoopPrefixMaterial seed keyPaid noReset
      have d0 : n0=m0:=congrArg Prod.fst matched
      have d1 : n1=m1:=congrArg (fun x=>x.2.1) matched
      have d2 : n2=m2:=congrArg (fun x=>x.2.2) matched
      have offset : texHierarchyPhysicalLabeledSearchOffsetMaterial key (current::tail)=
          texHierarchyUnaryFieldsLengthMaterial labelsList:=by
        rw [texHierarchyPhysicalLabeledSearchOffsetMaterial,ite_eq_left matched]
      rw [actual]
      have exactSame : texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchRowTableMaterial)
          keyPaid seed=texHierarchyOrdinaryRetagMaterial Sum.inl
            (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) keyPaid rawSeed):=same
      rw [exactSame]
      refine ⟨?_,?_,parked,echo⟩
      · have doneExact : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) keyPaid rawSeed).state=
            .inr (.inr (decide (n0=m0)&&decide (n1=m1),.inr (decide (n2=m2),2))):=done
        rw [show (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) keyPaid rawSeed)).state=
          Sum.inl (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) keyPaid rawSeed).state from rfl,doneExact]
        simp [d0,d1,d2]
      · exact head.trans (labelAddress.trans (congrArg (fun j=>c.heads 0+Int.ofNat j) offset.symm))
    · obtain ⟨front,last,fieldsEq,four⟩:=texHierarchyPhysicalFiveFieldsSplitMaterial fields rowFive
      have mismatch : (decide (n0=m0)&&decide (n1=m1)&&decide (n2=m2))=false:=by
        by_cases e0 : n0=m0 <;> by_cases e1 : n1=m1 <;> by_cases e2 : n2=m2
        · exact False.elim (matched (by dsimp [current,key];rw [e0,e1,e2]))
        · simp [e0,e1,e2]
        · simp [e0,e1,e2]
        · simp [e0,e1,e2]
        · simp [e0,e1,e2]
        · simp [e0,e1,e2]
        · simp [e0,e1,e2]
        · simp [e0,e1,e2]
      have physicalPayload : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>c.tape (0,z))
          (c.heads 0+Int.ofNat n0+1+Int.ofNat n1+1+Int.ofNat n2+1) (front++[last]):=by
        rw [labelAddress,←fieldsEq]
        exact payloadChart
      obtain ⟨done,head,parked,echo,early⟩:=texHierarchyPhysicalLabeledSearchRejectMaterial n0 m0 n1 m1 n2 m2 front four last
        mismatch c mode labels physicalPayload key0 end0 home0 key1 end1 home1 key2 end2 home2
      let skipPaid:=texHierarchyUnaryFieldsLengthMaterial fields
      let rowPaid:=keyPaid+1+skipPaid
      let reached:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchRowTableMaterial) rowPaid seed
      have skipEq : skipPaid=texHierarchyUnaryFieldsLengthMaterial (front++[last]):=congrArg texHierarchyUnaryFieldsLengthMaterial fieldsEq
      have first : ∀ t<rowPaid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchRowTableMaterial) t seed).state≠.inr 5:=by
        intro t ht
        exact early t (by dsimp [rowPaid] at ht;rw [←skipEq];exact ht)
      have actualDone : reached.state=.inr 5:=by
        unfold reached rowPaid
        rw [skipEq]
        exact done
      have reset:=texHierarchyPhysicalLabeledSearchLoopRejectedCutMaterial seed rowPaid first actualDone
      let next : TexHierarchyOrdinaryConfigurationMaterial 4 TexHierarchyPhysicalKeyCarryControlMaterial (Option Bool):=
        ⟨(true,.inl 0),reached.heads,reached.tape⟩
      have cut : texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchLoopTableMaterial)
          (rowPaid+1) seed=texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl next):=reset
      have nextHead : next.heads 0=c.heads 0+Int.ofNat (texHierarchyUnaryFieldsLengthMaterial (labelsList++fields)):=by
        have old : reached.heads 0=c.heads 0+Int.ofNat n0+1+Int.ofNat n1+1+Int.ofNat n2+1+Int.ofNat skipPaid:=by
          unfold reached rowPaid
          rw [skipEq]
          exact head
        change reached.heads 0=_
        rw [old,labelAddress,texHierarchyUnaryFieldsLengthAppendMaterial]
        simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.add_assoc,skipPaid]
      have nextParked : ∀ i,i≠0 → next.heads i=c.heads i:=by
        intro i other
        change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchRowTableMaterial)
          (keyPaid+1+skipPaid) seed).heads i=c.heads i
        rw [skipEq]
        exact parked i other
      have nextTape : next.tape=c.tape:=by
        change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchRowTableMaterial)
          (keyPaid+1+skipPaid) seed).tape=c.tape
        rw [skipEq]
        exact echo
      have nextLoaded : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>next.tape (0,z)) (next.heads 0) (texHierarchyLabeledRowsFieldsMaterial tail):=by
        rw [nextTape,nextHead]
        exact tailChart
      have k0 : ∀ j<m0,next.tape (1,next.heads 1+Int.ofNat j)=some true:=by
        intro j hj;rw [nextTape,nextParked 1 (by decide)];exact key0 j hj
      have e0 : next.tape (1,next.heads 1+Int.ofNat m0)=some false:=by rw [nextTape,nextParked 1 (by decide)];exact end0
      have h0 : next.tape (1,next.heads 1-1)=none:=by rw [nextTape,nextParked 1 (by decide)];exact home0
      have k1 : ∀ j<m1,next.tape (2,next.heads 2+Int.ofNat j)=some true:=by
        intro j hj;rw [nextTape,nextParked 2 (by decide)];exact key1 j hj
      have e1 : next.tape (2,next.heads 2+Int.ofNat m1)=some false:=by rw [nextTape,nextParked 2 (by decide)];exact end1
      have h1 : next.tape (2,next.heads 2-1)=none:=by rw [nextTape,nextParked 2 (by decide)];exact home1
      have k2 : ∀ j<m2,next.tape (3,next.heads 3+Int.ofNat j)=some true:=by
        intro j hj;rw [nextTape,nextParked 3 (by decide)];exact key2 j hj
      have e2 : next.tape (3,next.heads 3+Int.ofNat m2)=some false:=by rw [nextTape,nextParked 3 (by decide)];exact end2
      have h2 : next.tape (3,next.heads 3-1)=none:=by rw [nextTape,nextParked 3 (by decide)];exact home2
      have laterLookup : texHierarchyLabeledLookupMaterial key tail=some payload:=by
        change texHierarchyLabeledLookupMaterial key (current::tail)=some payload at lookup
        rw [texHierarchyLabeledLookupMaterial,ite_eq_right matched] at lookup
        exact lookup
      obtain ⟨laterMode,laterHead,laterParked,laterTape⟩:=ih laterLookup tailFive next rfl nextLoaded k0 e0 h0 k1 e1 h1 k2 e2 h2
      have clock : paid=(rowPaid+1)+texHierarchyPhysicalLabeledSearchPaidMaterial key tail:=by
        change texHierarchyPhysicalLabeledSearchPaidMaterial key (current::tail)=_
        rw [texHierarchyPhysicalLabeledSearchPaidMaterial,ite_eq_right matched]
      have replay : out=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchLoopTableMaterial)
        (texHierarchyPhysicalLabeledSearchPaidMaterial key tail)
        (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl next)):=by
        unfold out
        rw [clock,texHierarchyPrimitiveRunAppendMaterial,cut]
      have offset : texHierarchyPhysicalLabeledSearchOffsetMaterial key (current::tail)=
        texHierarchyUnaryFieldsLengthMaterial (labelsList++fields)+texHierarchyPhysicalLabeledSearchOffsetMaterial key tail:=by
        rw [texHierarchyPhysicalLabeledSearchOffsetMaterial,ite_eq_right matched]
        rfl
      rw [replay]
      refine ⟨laterMode,?_,?_,laterTape.trans nextTape⟩
      · rw [laterHead,nextHead]
        change c.heads 0+Int.ofNat (texHierarchyUnaryFieldsLengthMaterial (labelsList++fields))+
          Int.ofNat (texHierarchyPhysicalLabeledSearchOffsetMaterial key tail)=
          c.heads 0+Int.ofNat (texHierarchyPhysicalLabeledSearchOffsetMaterial key (current::tail))
        rw [offset]
        simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.add_assoc]
      · intro i other
        exact (laterParked i other).trans (nextParked i other)

end TwoTapes.Physical.Preparation
