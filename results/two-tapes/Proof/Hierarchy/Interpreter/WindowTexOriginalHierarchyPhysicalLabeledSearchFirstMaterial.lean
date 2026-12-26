module
public import WindowTexOriginalHierarchyPhysicalLabeledSearchFieldsMaterial
public import WindowTexOriginalHierarchyPhysicalLabeledSearchMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Every strict comparison prefix of one actual loaded row
excludes the successful full three-key comparison. This is
the physical first-hit fact needed to mount the payload bank. -/
theorem texHierarchyPhysicalLabeledSearchRowFirstMaterial
    (n0 m0 n1 m1 n2 m2 : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 4 TexHierarchyPhysicalKeyCarryControlMaterial (Option Bool))
    (mode : c.state=(true,.inl 0))
    (labels : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>c.tape (0,z)) (c.heads 0) [n0,n1,n2])
    (key0 : ∀ j<m0,c.tape (1,c.heads 1+Int.ofNat j)=some true)
    (end0 : c.tape (1,c.heads 1+Int.ofNat m0)=some false) (home0 : c.tape (1,c.heads 1-1)=none)
    (key1 : ∀ j<m1,c.tape (2,c.heads 2+Int.ofNat j)=some true)
    (end1 : c.tape (2,c.heads 2+Int.ofNat m1)=some false) (home1 : c.tape (2,c.heads 2-1)=none)
    (key2 : ∀ j<m2,c.tape (3,c.heads 3+Int.ofNat j)=some true)
    (end2 : c.tape (3,c.heads 3+Int.ofNat m2)=some false) (home2 : c.tape (3,c.heads 3-1)=none) :
    let seed:=texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    let keyPaid:=texHierarchyPhysicalLabeledKeyPaidMaterial n0 m0 n1 m1 n2 m2
    (∀ t<keyPaid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchLoopTableMaterial)
      t seed).state≠.inl (.inr (.inr (true,.inr (true,2))))) ∧
    (¬(n0=m0∧n1=m1∧n2=m2) →
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchLoopTableMaterial)
        keyPaid seed).state≠.inl (.inr (.inr (true,.inr (true,2))))) :=by
  intro seed keyPaid
  let T:=texHierarchyPhysicalThreeKeyTableMaterial (0:Fin 4) 1 2 3
  let U:=texHierarchyPhysicalPayloadSkipTableMaterial (0:Fin 4)
  let rawSeed : TexHierarchyOrdinaryConfigurationMaterial 4 TexHierarchyPhysicalThreeKeyControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl c
  obtain ⟨_same,done,_head,_parked,_echo,early,_gate⟩:=texHierarchyPhysicalLabeledSearchRowCompareMaterial
    n0 m0 n1 m1 n2 m2 c mode labels key0 end0 home0 key1 end1 home1 key2 end2 home2
  have labelRaw : (∀ j<n0,c.tape (0,c.heads 0+Int.ofNat j)=some true) ∧ c.tape (0,c.heads 0+Int.ofNat n0)=some false ∧
    (∀ j<n1,c.tape (0,c.heads 0+Int.ofNat n0+1+Int.ofNat j)=some true) ∧
    c.tape (0,c.heads 0+Int.ofNat n0+1+Int.ofNat n1)=some false ∧
    (∀ j<n2,c.tape (0,c.heads 0+Int.ofNat n0+1+Int.ofNat n1+1+Int.ofNat j)=some true) ∧
    c.tape (0,c.heads 0+Int.ofNat n0+1+Int.ofNat n1+1+Int.ofNat n2)=some false ∧ True:=labels
  obtain ⟨l0,e0,l1,e1,l2,e2,_⟩:=labelRaw
  obtain ⟨_d,_h,_p,_e,first⟩:=texHierarchyPhysicalThreeKeyFirstMaterial (0:Fin 4) 1 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    n0 m0 n1 m1 n2 m2 c mode l0 e0 key0 end0 home0 l1 e1 key1 end1 home1 l2 e2 key2 end2 home2
  have noReset : ∀ t<keyPaid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchRowTableMaterial) t seed).state≠.inr 5:=by
    intro t ht
    have prior:=texHierarchyOrdinaryPhaseLeftRunMaterial T U texHierarchyPhysicalLabeledSearchRowGateMaterial rawSeed t
      (fun j hj=>early j (Nat.lt_trans hj ht))
    change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPhaseTableMaterial T U texHierarchyPhysicalLabeledSearchRowGateMaterial)) t
      (texHierarchyOrdinaryRetagMaterial Sum.inl rawSeed)).state≠.inr 5
    rw [prior]
    exact Sum.inl_ne_inr
  have same (t : Nat) (ht : t≤keyPaid) :
      texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchLoopTableMaterial) t seed=
      texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t rawSeed):=by
    calc
      _=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchRowTableMaterial) t seed:=
        texHierarchyPhysicalLabeledSearchLoopPrefixMaterial seed t (fun j hj=>noReset j (Nat.lt_of_lt_of_le hj ht))
      _=_:=texHierarchyOrdinaryPhaseLeftRunMaterial T U texHierarchyPhysicalLabeledSearchRowGateMaterial rawSeed t
        (fun j hj=>early j (Nat.lt_of_lt_of_le hj ht))
  refine ⟨?_,?_⟩
  · intro t ht impossible
    rw [same t (Nat.le_of_lt ht)] at impossible
    exact first t ht true true (Sum.inl.inj impossible)
  · intro mismatch impossible
    rw [same keyPaid (Nat.le_refl _)] at impossible
    have actual : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) keyPaid rawSeed).state=
      .inr (.inr (true,.inr (true,2))):=Sum.inl.inj impossible
    have bitEq : (.inr (.inr (decide (n0=m0)&&decide (n1=m1),.inr (decide (n2=m2),2))):TexHierarchyPhysicalThreeKeyControlMaterial)=
        .inr (.inr (true,.inr (true,2))):=done.symm.trans actual
    have p:=Sum.inr.inj (Sum.inr.inj bitEq)
    have left : decide (n0=m0)&&decide (n1=m1)=true:=congrArg Prod.fst p
    have right : decide (n2=m2)=true:=congrArg Prod.fst (Sum.inr.inj (congrArg Prod.snd p))
    have e0 : n0=m0:=by
      by_contra neq
      simp [neq] at left
    have e1 : n1=m1:=by
      by_contra neq
      simp [neq] at left
    exact mismatch ⟨e0,e1,of_decide_eq_true right⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation

theorem texHierarchyPhysicalLabeledSearchFirstMaterial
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
    ∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchLoopTableMaterial)
      t seed).state≠.inl (.inr (.inr (true,.inr (true,2)))) :=by
  induction rows generalizing c with
  | nil=>simp [texHierarchyLabeledLookupMaterial] at lookup
  | cons row tail ih=>
    intro paid seed t ht impossible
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
    have rowFirst:=texHierarchyPhysicalLabeledSearchRowFirstMaterial n0 m0 n1 m1 n2 m2 c mode labels key0 end0 home0 key1 end1 home1 key2 end2 home2
    by_cases matched : current.1=key
    · have clock : paid=keyPaid:=by
        change texHierarchyPhysicalLabeledSearchPaidMaterial key (current::tail)=keyPaid
        rw [texHierarchyPhysicalLabeledSearchPaidMaterial,ite_eq_left matched]
      rw [clock] at ht
      exact rowFirst.1 t ht impossible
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
      have clock : paid=(rowPaid+1)+texHierarchyPhysicalLabeledSearchPaidMaterial key tail:=by
        change texHierarchyPhysicalLabeledSearchPaidMaterial key (current::tail)=_
        rw [texHierarchyPhysicalLabeledSearchPaidMaterial,ite_eq_right matched]
      by_cases prior : t<rowPaid+1
      · have within : t≤rowPaid:=by omega
        have prefixEq : texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchLoopTableMaterial) t seed=
            texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchRowTableMaterial) t seed:=
          texHierarchyPhysicalLabeledSearchLoopPrefixMaterial seed t (fun j hj=>first j (Nat.lt_of_lt_of_le hj within))
        by_cases comparison : t<keyPaid
        · exact rowFirst.1 t comparison impossible
        · by_cases atKey : t=keyPaid
          · subst t
            have mismatchKey : ¬(n0=m0∧n1=m1∧n2=m2):=by
              intro e
              exact matched (by dsimp [current,key];rw [e.1,e.2.1,e.2.2])
            exact rowFirst.2 mismatchKey impossible
          · obtain ⟨_same,_done,_head,_parked,_echo,noGate,gate⟩:=
              texHierarchyPhysicalLabeledSearchRowCompareMaterial n0 m0 n1 m1 n2 m2 c mode labels key0 end0 home0 key1 end1 home1 key2 end2 home2
            let T:=texHierarchyPhysicalThreeKeyTableMaterial (0:Fin 4) 1 2 3
            let U:=texHierarchyPhysicalPayloadSkipTableMaterial (0:Fin 4)
            let rawSeed : TexHierarchyOrdinaryConfigurationMaterial 4 TexHierarchyPhysicalThreeKeyControlMaterial (Option Bool):=
              texHierarchyOrdinaryRetagMaterial Sum.inl c
            have hit : texHierarchyPhysicalLabeledSearchRowGateMaterial
                (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) keyPaid rawSeed).state=some 0:=by
              rw [gate,mismatch]
              rfl
            let j:=t-(keyPaid+1)
            have date : t=keyPaid+1+j:=by dsimp [j];omega
            have phase:=texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalLabeledSearchRowGateMaterial rawSeed keyPaid j 0 noGate hit
            rw [prefixEq,date] at impossible
            change (texHierarchyPrimitiveRunMaterial
              (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPhaseTableMaterial T U texHierarchyPhysicalLabeledSearchRowGateMaterial))
              (keyPaid+1+j) (texHierarchyOrdinaryRetagMaterial Sum.inl rawSeed)).state=_ at impossible
            rw [phase] at impossible
            exact Sum.inr_ne_inl impossible
      · let j:=t-(rowPaid+1)
        have date : t=rowPaid+1+j:=by dsimp [j];omega
        rw [clock] at ht
        have short : j<texHierarchyPhysicalLabeledSearchPaidMaterial key tail:=by omega
        have actual : texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchLoopTableMaterial) t seed=
          texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchLoopTableMaterial) j
            (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl next)):=by
          rw [date,texHierarchyPrimitiveRunAppendMaterial,cut]
        rw [actual] at impossible
        exact ih laterLookup tailFive next rfl nextLoaded k0 e0 h0 k1 e1 h1 k2 e2 h2 j short impossible

end TwoTapes.Physical.Preparation
