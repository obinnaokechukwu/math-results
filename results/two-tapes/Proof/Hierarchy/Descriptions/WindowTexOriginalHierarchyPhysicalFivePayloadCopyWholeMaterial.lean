module
public import WindowTexOriginalHierarchyPhysicalFivePayloadCopyRowsMaterial
public import WindowTexOriginalHierarchyPhysicalLambdaFrameMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexOriginalHierarchyPhysicalPayloadSkipWholeMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- A real field from the attained description head is
written into the currently selected one of five scratch tapes.
The same fixed table performs its true copy, true rewind, and
one actual finite index-advance row. No future field supplied. -/
theorem texHierarchyPhysicalFivePayloadCopyFieldMaterial (j : Fin 5) (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 9 (Fin 3) (Option Bool)) (mode : c.state=0)
    (marks : ∀ i<n,c.tape (0,c.heads 0+Int.ofNat i)=some true)
    (delimiter : c.tape (0,c.heads 0+Int.ofNat n)=some false)
    (home : c.tape (texHierarchyPhysicalPayloadScratchMaterial j,c.heads (texHierarchyPhysicalPayloadScratchMaterial j)-1)=none) :
    let s:=texHierarchyPhysicalPayloadScratchMaterial j
    let seed:=texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalFivePayloadRetagMaterial j) (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFivePayloadCopyTableMaterial)
      (n+1+1+(n+2)+1) seed
    out.state=texHierarchyPhysicalFivePayloadNextMaterial j ∧ out.heads 0=c.heads 0+Int.ofNat (n+1) ∧
    (∀ i,i≠0 → out.heads i=c.heads i) ∧ TexHierarchyPhysicalUnaryOperandMaterial out s (c.heads s) n ∧
    (∀ i,i≠s → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<n+1+1+(n+2)+1,
      ∃ q : Fin 3⊕Fin 4,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFivePayloadCopyTableMaterial) t seed).state=.inl (j,q)) :=by
  intro s seed out
  have apart : (0:Fin 9)≠s:=by
    intro eq
    have h:=congrArg Fin.val eq
    change 0=j.val+4 at h
    omega
  let T:=texHierarchyPhysicalPayloadCopyHomeTableMaterial (0:Fin 9) s
  let paid:=n+1+1+(n+2)
  let base : TexHierarchyOrdinaryConfigurationMaterial 9 (Fin 3⊕Fin 4) (Option Bool):=texHierarchyOrdinaryRetagMaterial Sum.inl c
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid base
  obtain ⟨done,h0,hs,source,sl,sr,sh,_ext,parked,echo,first⟩:=
    texHierarchyPhysicalPayloadCopyHomeMaterial (0:Fin 9) s apart n c mode marks delimiter home
  have before:=texHierarchyPhysicalFivePayloadPrefixMaterial j base paid first
  have actual : out=⟨texHierarchyPhysicalFivePayloadNextMaterial j,mid.heads,mid.tape⟩:=by
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFivePayloadCopyTableMaterial)
      (paid+1) seed=_
    rw [texHierarchyPrimitiveRunAppendMaterial, before]
    exact texHierarchyPhysicalFivePayloadTerminalMaterial j mid done
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [actual]
  · rw [actual];exact h0
  · intro i not0
    rw [actual]
    by_cases atS : i=s
    · subst i;exact hs
    · exact parked i not0 atS
  · refine ⟨?_,?_,?_⟩
    · intro i hi
      rw [actual,←hs]
      exact sl i hi
    · rw [actual,←hs];exact sr
    · rw [actual,←hs];exact sh
  · intro i notS z
    rw [actual]
    by_cases at0 : i=0
    · subst i;exact source z
    · exact echo i at0 notS z
  · intro t ht
    have prior : t≤paid:=by dsimp [paid];omega
    have same:=texHierarchyPhysicalFivePayloadPrefixMaterial j base t (fun i hi=>first i (Nat.lt_of_lt_of_le hi prior))
    refine ⟨(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t base).state,?_⟩
    exact congrArg (fun x=>x.state) same

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation

/-- Literal five-field payload capture on a fixed nine-tape table.
The input description is read-only. The actual physical five
values are written on five independent scratch tapes and all
scratch heads are returned, with each real field seam counted. -/
theorem texHierarchyPhysicalFivePayloadCopyWholeMaterial (n0 n1 n2 n3 n4 : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 9 (Fin 3) (Option Bool)) (mode : c.state=0)
    (chart : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>c.tape (0,z)) (c.heads 0) [n0,n1,n2,n3,n4])
    (homes : ∀ j : Fin 5,c.tape (texHierarchyPhysicalPayloadScratchMaterial j,c.heads (texHierarchyPhysicalPayloadScratchMaterial j)-1)=none) :
    let seed:=texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalFivePayloadRetagMaterial 0) (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    let paid:=(n0+1+1+(n0+2)+1)+(n1+1+1+(n1+2)+1)+(n2+1+1+(n2+2)+1)+(n3+1+1+(n3+2)+1)+(n4+1+1+(n4+2)+1)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFivePayloadCopyTableMaterial) paid seed
    out.state=.inr () ∧ out.heads 0=c.heads 0+Int.ofNat (texHierarchyUnaryFieldsLengthMaterial [n0,n1,n2,n3,n4]) ∧
    (∀ i,i≠0 → out.heads i=c.heads i) ∧ (∀ i : Fin 9,i.val<4 → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    TexHierarchyPhysicalUnaryOperandMaterial out (texHierarchyPhysicalPayloadScratchMaterial 0) (c.heads (texHierarchyPhysicalPayloadScratchMaterial 0)) n0 ∧
    TexHierarchyPhysicalUnaryOperandMaterial out (texHierarchyPhysicalPayloadScratchMaterial 1) (c.heads (texHierarchyPhysicalPayloadScratchMaterial 1)) n1 ∧
    TexHierarchyPhysicalUnaryOperandMaterial out (texHierarchyPhysicalPayloadScratchMaterial 2) (c.heads (texHierarchyPhysicalPayloadScratchMaterial 2)) n2 ∧
    TexHierarchyPhysicalUnaryOperandMaterial out (texHierarchyPhysicalPayloadScratchMaterial 3) (c.heads (texHierarchyPhysicalPayloadScratchMaterial 3)) n3 ∧
    TexHierarchyPhysicalUnaryOperandMaterial out (texHierarchyPhysicalPayloadScratchMaterial 4) (c.heads (texHierarchyPhysicalPayloadScratchMaterial 4)) n4 :=by
  intro seed paid out
  let T:=texHierarchyPhysicalFivePayloadCopyTableMaterial
  let c0:=c
  have chart0 : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>c0.tape (0,z)) (c0.heads 0) [n0,n1,n2,n3,n4]:=chart
  have initialHome0 : ∀ j : Fin 5,c0.tape (texHierarchyPhysicalPayloadScratchMaterial j,c0.heads (texHierarchyPhysicalPayloadScratchMaterial j)-1)=none:=homes
  obtain ⟨marks0,end0,tail0⟩:=chart0
  let s0:=texHierarchyPhysicalPayloadScratchMaterial (0:Fin 5)
  let seed0:=texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalFivePayloadRetagMaterial 0) (texHierarchyOrdinaryRetagMaterial Sum.inl c0)
  let out0:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (n0+1+1+(n0+2)+1) seed0
  obtain ⟨done0,head0,parked0,field0,echo0,_first0⟩:=texHierarchyPhysicalFivePayloadCopyFieldMaterial 0 n0 c0 mode
    marks0 end0 (initialHome0 0)
  let c1 : TexHierarchyOrdinaryConfigurationMaterial 9 (Fin 3) (Option Bool):=⟨0,out0.heads,out0.tape⟩
  have seam0 : out0=texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalFivePayloadRetagMaterial 1) (texHierarchyOrdinaryRetagMaterial Sum.inl c1):=by
    apply texHierarchyOrdinaryConfigurationExtMaterial
    · exact done0
    · rfl
    · rfl
  have nextHead0 : c1.heads 0=c0.heads 0+Int.ofNat n0+1:=by
    have head : c1.heads 0=c0.heads 0+Int.ofNat (n0+1):=head0
    rw [head]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one,Int.add_assoc]
  have nextTape0 : (fun z=>c1.tape (0,z))=(fun z=>c0.tape (0,z)):=by
    funext z
    exact echo0 0 (by decide) z
  have chart1 : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>c1.tape (0,z)) (c1.heads 0) [n1,n2,n3,n4]:=by
    rw [nextHead0,nextTape0]
    exact tail0
  have initialHome1 : ∀ j : Fin 5,0<j.val → c1.tape (texHierarchyPhysicalPayloadScratchMaterial j,c1.heads (texHierarchyPhysicalPayloadScratchMaterial j)-1)=none:=by
    intro j later
    have not0 : texHierarchyPhysicalPayloadScratchMaterial j≠0:=by
      intro eq
      have h:=congrArg Fin.val eq
      change j.val+4=0 at h
      omega
    have notSame : texHierarchyPhysicalPayloadScratchMaterial j≠s0:=by
      intro eq
      have h:=congrArg Fin.val eq
      change j.val+4=0+4 at h
      omega
    have sameHead : c1.heads (texHierarchyPhysicalPayloadScratchMaterial j)=c0.heads (texHierarchyPhysicalPayloadScratchMaterial j):=parked0 _ not0
    rw [sameHead]
    exact (echo0 _ notSame _).trans (initialHome0 j)
  obtain ⟨marks1,end1,tail1⟩:=chart1
  let s1:=texHierarchyPhysicalPayloadScratchMaterial (1:Fin 5)
  let seed1:=texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalFivePayloadRetagMaterial 1) (texHierarchyOrdinaryRetagMaterial Sum.inl c1)
  let out1:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (n1+1+1+(n1+2)+1) seed1
  obtain ⟨done1,head1,parked1,field1,echo1,_first1⟩:=texHierarchyPhysicalFivePayloadCopyFieldMaterial 1 n1 c1 rfl
    marks1 end1 (initialHome1 1 (by decide))
  let c2 : TexHierarchyOrdinaryConfigurationMaterial 9 (Fin 3) (Option Bool):=⟨0,out1.heads,out1.tape⟩
  have seam1 : out1=texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalFivePayloadRetagMaterial 2) (texHierarchyOrdinaryRetagMaterial Sum.inl c2):=by
    apply texHierarchyOrdinaryConfigurationExtMaterial
    · exact done1
    · rfl
    · rfl
  have nextHead1 : c2.heads 0=c1.heads 0+Int.ofNat n1+1:=by
    have head : c2.heads 0=c1.heads 0+Int.ofNat (n1+1):=head1
    rw [head]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one,Int.add_assoc]
  have nextTape1 : (fun z=>c2.tape (0,z))=(fun z=>c1.tape (0,z)):=by
    funext z
    exact echo1 0 (by decide) z
  have chart2 : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>c2.tape (0,z)) (c2.heads 0) [n2,n3,n4]:=by
    rw [nextHead1,nextTape1]
    exact tail1
  have initialHome2 : ∀ j : Fin 5,1<j.val → c2.tape (texHierarchyPhysicalPayloadScratchMaterial j,c2.heads (texHierarchyPhysicalPayloadScratchMaterial j)-1)=none:=by
    intro j later
    have not0 : texHierarchyPhysicalPayloadScratchMaterial j≠0:=by
      intro eq
      have h:=congrArg Fin.val eq
      change j.val+4=0 at h
      omega
    have notSame : texHierarchyPhysicalPayloadScratchMaterial j≠s1:=by
      intro eq
      have h:=congrArg Fin.val eq
      change j.val+4=1+4 at h
      omega
    have sameHead : c2.heads (texHierarchyPhysicalPayloadScratchMaterial j)=c1.heads (texHierarchyPhysicalPayloadScratchMaterial j):=parked1 _ not0
    rw [sameHead]
    exact (echo1 _ notSame _).trans (initialHome1 j (by omega))
  obtain ⟨marks2,end2,tail2⟩:=chart2
  let s2:=texHierarchyPhysicalPayloadScratchMaterial (2:Fin 5)
  let seed2:=texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalFivePayloadRetagMaterial 2) (texHierarchyOrdinaryRetagMaterial Sum.inl c2)
  let out2:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (n2+1+1+(n2+2)+1) seed2
  obtain ⟨done2,head2,parked2,field2,echo2,_first2⟩:=texHierarchyPhysicalFivePayloadCopyFieldMaterial 2 n2 c2 rfl
    marks2 end2 (initialHome2 2 (by decide))
  let c3 : TexHierarchyOrdinaryConfigurationMaterial 9 (Fin 3) (Option Bool):=⟨0,out2.heads,out2.tape⟩
  have seam2 : out2=texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalFivePayloadRetagMaterial 3) (texHierarchyOrdinaryRetagMaterial Sum.inl c3):=by
    apply texHierarchyOrdinaryConfigurationExtMaterial
    · exact done2
    · rfl
    · rfl
  have nextHead2 : c3.heads 0=c2.heads 0+Int.ofNat n2+1:=by
    have head : c3.heads 0=c2.heads 0+Int.ofNat (n2+1):=head2
    rw [head]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one,Int.add_assoc]
  have nextTape2 : (fun z=>c3.tape (0,z))=(fun z=>c2.tape (0,z)):=by
    funext z
    exact echo2 0 (by decide) z
  have chart3 : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>c3.tape (0,z)) (c3.heads 0) [n3,n4]:=by
    rw [nextHead2,nextTape2]
    exact tail2
  have initialHome3 : ∀ j : Fin 5,2<j.val → c3.tape (texHierarchyPhysicalPayloadScratchMaterial j,c3.heads (texHierarchyPhysicalPayloadScratchMaterial j)-1)=none:=by
    intro j later
    have not0 : texHierarchyPhysicalPayloadScratchMaterial j≠0:=by
      intro eq
      have h:=congrArg Fin.val eq
      change j.val+4=0 at h
      omega
    have notSame : texHierarchyPhysicalPayloadScratchMaterial j≠s2:=by
      intro eq
      have h:=congrArg Fin.val eq
      change j.val+4=2+4 at h
      omega
    have sameHead : c3.heads (texHierarchyPhysicalPayloadScratchMaterial j)=c2.heads (texHierarchyPhysicalPayloadScratchMaterial j):=parked2 _ not0
    rw [sameHead]
    exact (echo2 _ notSame _).trans (initialHome2 j (by omega))
  obtain ⟨marks3,end3,tail3⟩:=chart3
  let s3:=texHierarchyPhysicalPayloadScratchMaterial (3:Fin 5)
  let seed3:=texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalFivePayloadRetagMaterial 3) (texHierarchyOrdinaryRetagMaterial Sum.inl c3)
  let out3:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (n3+1+1+(n3+2)+1) seed3
  obtain ⟨done3,head3,parked3,field3,echo3,_first3⟩:=texHierarchyPhysicalFivePayloadCopyFieldMaterial 3 n3 c3 rfl
    marks3 end3 (initialHome3 3 (by decide))
  let c4 : TexHierarchyOrdinaryConfigurationMaterial 9 (Fin 3) (Option Bool):=⟨0,out3.heads,out3.tape⟩
  have seam3 : out3=texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalFivePayloadRetagMaterial 4) (texHierarchyOrdinaryRetagMaterial Sum.inl c4):=by
    apply texHierarchyOrdinaryConfigurationExtMaterial
    · exact done3
    · rfl
    · rfl
  have nextHead3 : c4.heads 0=c3.heads 0+Int.ofNat n3+1:=by
    have head : c4.heads 0=c3.heads 0+Int.ofNat (n3+1):=head3
    rw [head]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one,Int.add_assoc]
  have nextTape3 : (fun z=>c4.tape (0,z))=(fun z=>c3.tape (0,z)):=by
    funext z
    exact echo3 0 (by decide) z
  have chart4 : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>c4.tape (0,z)) (c4.heads 0) [n4]:=by
    rw [nextHead3,nextTape3]
    exact tail3
  have initialHome4 : ∀ j : Fin 5,3<j.val → c4.tape (texHierarchyPhysicalPayloadScratchMaterial j,c4.heads (texHierarchyPhysicalPayloadScratchMaterial j)-1)=none:=by
    intro j later
    have not0 : texHierarchyPhysicalPayloadScratchMaterial j≠0:=by
      intro eq
      have h:=congrArg Fin.val eq
      change j.val+4=0 at h
      omega
    have notSame : texHierarchyPhysicalPayloadScratchMaterial j≠s3:=by
      intro eq
      have h:=congrArg Fin.val eq
      change j.val+4=3+4 at h
      omega
    have sameHead : c4.heads (texHierarchyPhysicalPayloadScratchMaterial j)=c3.heads (texHierarchyPhysicalPayloadScratchMaterial j):=parked3 _ not0
    rw [sameHead]
    exact (echo3 _ notSame _).trans (initialHome3 j (by omega))
  obtain ⟨marks4,end4,_tail4⟩:=chart4
  let s4:=texHierarchyPhysicalPayloadScratchMaterial (4:Fin 5)
  let seed4:=texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalFivePayloadRetagMaterial 4) (texHierarchyOrdinaryRetagMaterial Sum.inl c4)
  let out4:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (n4+1+1+(n4+2)+1) seed4
  obtain ⟨done4,head4,parked4,field4,echo4,_first4⟩:=texHierarchyPhysicalFivePayloadCopyFieldMaterial 4 n4 c4 rfl
    marks4 end4 (initialHome4 4 (by decide))
  have actual : out=out4:=by
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid seed=out4
    have clock : paid=(n0+1+1+(n0+2)+1)+((n1+1+1+(n1+2)+1)+((n2+1+1+(n2+2)+1)+((n3+1+1+(n3+2)+1)+(n4+1+1+(n4+2)+1)))):=by dsimp [paid];omega
    rw [clock,texHierarchyPrimitiveRunAppendMaterial]
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) ((n1+1+1+(n1+2)+1)+((n2+1+1+(n2+2)+1)+((n3+1+1+(n3+2)+1)+((n4+1+1+(n4+2)+1))))) out0=out4
    rw [seam0,texHierarchyPrimitiveRunAppendMaterial]
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) ((n2+1+1+(n2+2)+1)+((n3+1+1+(n3+2)+1)+((n4+1+1+(n4+2)+1)))) out1=out4
    rw [seam1,texHierarchyPrimitiveRunAppendMaterial]
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) ((n3+1+1+(n3+2)+1)+((n4+1+1+(n4+2)+1))) out2=out4
    rw [seam2,texHierarchyPrimitiveRunAppendMaterial]
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) ((n4+1+1+(n4+2)+1)) out3=out4
    rw [seam3] <;> rfl
  have allParked : ∀ i,i≠0 → out.heads i=c.heads i:=by
    intro i h
    rw [actual]
    exact (parked4 i h).trans ((parked3 i h).trans ((parked2 i h).trans ((parked1 i h).trans (parked0 i h))))
  have headFinal : out.heads 0=c.heads 0+Int.ofNat (texHierarchyUnaryFieldsLengthMaterial [n0,n1,n2,n3,n4]):=by
    calc
      out.heads 0=out4.heads 0:=congrArg (fun y=>y.heads 0) actual
      _=c4.heads 0+Int.ofNat (n4+1):=head4
      _=(c3.heads 0+Int.ofNat n3+1)+Int.ofNat (n4+1):=congrArg (fun h=>h+Int.ofNat (n4+1)) nextHead3
      _=((c2.heads 0+Int.ofNat n2+1)+Int.ofNat n3+1)+Int.ofNat (n4+1):=
        congrArg (fun h=>(h+Int.ofNat n3+1)+Int.ofNat (n4+1)) nextHead2
      _=(((c1.heads 0+Int.ofNat n1+1)+Int.ofNat n2+1)+Int.ofNat n3+1)+Int.ofNat (n4+1):=
        congrArg (fun h=>((h+Int.ofNat n2+1)+Int.ofNat n3+1)+Int.ofNat (n4+1)) nextHead1
      _=((((c.heads 0+Int.ofNat n0+1)+Int.ofNat n1+1)+Int.ofNat n2+1)+Int.ofNat n3+1)+Int.ofNat (n4+1):=
        congrArg (fun h=>(((h+Int.ofNat n1+1)+Int.ofNat n2+1)+Int.ofNat n3+1)+Int.ofNat (n4+1)) nextHead0
      _=c.heads 0+Int.ofNat (texHierarchyUnaryFieldsLengthMaterial [n0,n1,n2,n3,n4]):=by
        simp only [texHierarchyUnaryFieldsLengthMaterial,Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one,Nat.add_zero]
        omega
  have heldPrefix : ∀ i : Fin 9,i.val<4 → ∀ z,out.tape (i,z)=c.tape (i,z):=by
    intro i hi z
    rw [actual]
    have n0' : i≠s0:=by intro eq;have e:=congrArg Fin.val eq;change i.val=0+4 at e;omega
    have n1' : i≠s1:=by intro eq;have e:=congrArg Fin.val eq;change i.val=1+4 at e;omega
    have n2' : i≠s2:=by intro eq;have e:=congrArg Fin.val eq;change i.val=2+4 at e;omega
    have n3' : i≠s3:=by intro eq;have e:=congrArg Fin.val eq;change i.val=3+4 at e;omega
    have n4' : i≠s4:=by intro eq;have e:=congrArg Fin.val eq;change i.val=4+4 at e;omega
    exact (echo4 i n4' z).trans ((echo3 i n3' z).trans ((echo2 i n2' z).trans ((echo1 i n1' z).trans (echo0 i n0' z))))
  have tape0 (z : Int) : out.tape (s0,z)=out0.tape (s0,z):=by
    rw [actual]
    exact (echo4 s0 (by decide) z).trans ((echo3 s0 (by decide) z).trans ((echo2 s0 (by decide) z).trans ((echo1 s0 (by decide) z))))
  have result0 : TexHierarchyPhysicalUnaryOperandMaterial out s0 (c.heads s0) n0:=by
    refine ⟨?_,?_,?_⟩
    · intro j hj;exact (tape0 _).trans (field0.1 j hj)
    · exact (tape0 _).trans field0.2.1
    · exact (tape0 _).trans field0.2.2
  have origin1 : c1.heads s1=c.heads s1:=(parked0 s1 (by decide))
  have tape1 (z : Int) : out.tape (s1,z)=out1.tape (s1,z):=by
    rw [actual]
    exact (echo4 s1 (by decide) z).trans ((echo3 s1 (by decide) z).trans ((echo2 s1 (by decide) z)))
  have result1 : TexHierarchyPhysicalUnaryOperandMaterial out s1 (c.heads s1) n1:=by
    rw [←origin1]
    refine ⟨?_,?_,?_⟩
    · intro j hj;exact (tape1 _).trans (field1.1 j hj)
    · exact (tape1 _).trans field1.2.1
    · exact (tape1 _).trans field1.2.2
  have origin2 : c2.heads s2=c.heads s2:=(parked1 s2 (by decide)).trans (parked0 s2 (by decide))
  have tape2 (z : Int) : out.tape (s2,z)=out2.tape (s2,z):=by
    rw [actual]
    exact (echo4 s2 (by decide) z).trans (echo3 s2 (by decide) z)
  have result2 : TexHierarchyPhysicalUnaryOperandMaterial out s2 (c.heads s2) n2:=by
    rw [←origin2]
    refine ⟨?_,?_,?_⟩
    · intro j hj;exact (tape2 _).trans (field2.1 j hj)
    · exact (tape2 _).trans field2.2.1
    · exact (tape2 _).trans field2.2.2
  have origin3 : c3.heads s3=c.heads s3:=(parked2 s3 (by decide)).trans ((parked1 s3 (by decide)).trans ((parked0 s3 (by decide))))
  have tape3 (z : Int) : out.tape (s3,z)=out3.tape (s3,z):=by
    rw [actual]
    exact (echo4 s3 (by decide) z)
  have result3 : TexHierarchyPhysicalUnaryOperandMaterial out s3 (c.heads s3) n3:=by
    rw [←origin3]
    refine ⟨?_,?_,?_⟩
    · intro j hj;exact (tape3 _).trans (field3.1 j hj)
    · exact (tape3 _).trans field3.2.1
    · exact (tape3 _).trans field3.2.2
  have origin4 : c4.heads s4=c.heads s4:=(parked3 s4 (by decide)).trans ((parked2 s4 (by decide)).trans ((parked1 s4 (by decide)).trans ((parked0 s4 (by decide)))))
  have tape4 (z : Int) : out.tape (s4,z)=out4.tape (s4,z):=by
    rw [actual]
  have result4 : TexHierarchyPhysicalUnaryOperandMaterial out s4 (c.heads s4) n4:=by
    rw [←origin4]
    refine ⟨?_,?_,?_⟩
    · intro j hj;exact (tape4 _).trans (field4.1 j hj)
    · exact (tape4 _).trans field4.2.1
    · exact (tape4 _).trans field4.2.2
  refine ⟨?_,headFinal,allParked,heldPrefix,result0,result1,result2,result3,result4⟩
  rw [actual]
  exact done4

end TwoTapes.Physical.Preparation
