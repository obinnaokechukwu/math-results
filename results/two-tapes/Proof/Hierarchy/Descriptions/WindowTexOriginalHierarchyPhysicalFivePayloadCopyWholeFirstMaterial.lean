module
public import WindowTexOriginalHierarchyPhysicalFivePayloadCopyWholeMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

theorem texHierarchyPhysicalFivePayloadCopyWholeFirstMaterial (n0 n1 n2 n3 n4 : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 9 (Fin 3) (Option Bool)) (mode : c.state=0)
    (chart : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>c.tape (0,z)) (c.heads 0) [n0,n1,n2,n3,n4])
    (homes : ∀ j : Fin 5,c.tape (texHierarchyPhysicalPayloadScratchMaterial j,c.heads (texHierarchyPhysicalPayloadScratchMaterial j)-1)=none) :
    let seed:=texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalFivePayloadRetagMaterial 0) (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    let paid:=(n0+1+1+(n0+2)+1)+(n1+1+1+(n1+2)+1)+(n2+1+1+(n2+2)+1)+(n3+1+1+(n3+2)+1)+(n4+1+1+(n4+2)+1)
    ∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFivePayloadCopyTableMaterial) t seed).state≠.inr ():=by
  intro seed paid t ht impossible
  let T:=texHierarchyPhysicalFivePayloadCopyTableMaterial
  let c0:=c
  have chart0 : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>c0.tape (0,z)) (c0.heads 0) [n0,n1,n2,n3,n4]:=chart
  have initialHome0 : ∀ j : Fin 5,c0.tape (texHierarchyPhysicalPayloadScratchMaterial j,c0.heads (texHierarchyPhysicalPayloadScratchMaterial j)-1)=none:=homes
  obtain ⟨marks0,end0,tail0⟩:=chart0
  let s0:=texHierarchyPhysicalPayloadScratchMaterial (0:Fin 5)
  let seed0:=texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalFivePayloadRetagMaterial 0) (texHierarchyOrdinaryRetagMaterial Sum.inl c0)
  let out0:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (n0+1+1+(n0+2)+1) seed0
  obtain ⟨done0,head0,parked0,_field0,echo0,first0⟩:=texHierarchyPhysicalFivePayloadCopyFieldMaterial 0 n0 c0 mode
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
  obtain ⟨done1,head1,parked1,_field1,echo1,first1⟩:=texHierarchyPhysicalFivePayloadCopyFieldMaterial 1 n1 c1 rfl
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
  obtain ⟨done2,head2,parked2,_field2,echo2,first2⟩:=texHierarchyPhysicalFivePayloadCopyFieldMaterial 2 n2 c2 rfl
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
  obtain ⟨done3,head3,parked3,_field3,echo3,first3⟩:=texHierarchyPhysicalFivePayloadCopyFieldMaterial 3 n3 c3 rfl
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
  let seed4:=texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalFivePayloadRetagMaterial 4) (texHierarchyOrdinaryRetagMaterial Sum.inl c4)
  obtain ⟨_done4,_head4,_parked4,_field4,_echo4,first4⟩:=texHierarchyPhysicalFivePayloadCopyFieldMaterial 4 n4 c4 rfl
    marks4 end4 (initialHome4 4 (by decide))
  by_cases within0 : t<(n0+1+1+(n0+2)+1)
  · obtain ⟨_q,state⟩:=first0 t within0
    exact Sum.inl_ne_inr (state.symm.trans impossible)
  · let j1:=t-(n0+1+1+(n0+2)+1)
    have date0 : t=(n0+1+1+(n0+2)+1)+j1:=by dsimp [j1];omega
    have same0 : texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed=
        texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j1 seed1:=by
      rw [date0,texHierarchyPrimitiveRunAppendMaterial]
      change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j1 out0=_
      rw [seam0] <;> rfl
    rw [same0] at impossible
    by_cases within1 : j1<(n1+1+1+(n1+2)+1)
    · obtain ⟨_q,state⟩:=first1 j1 within1
      exact Sum.inl_ne_inr (state.symm.trans impossible)
    · let j2:=j1-(n1+1+1+(n1+2)+1)
      have date1 : j1=(n1+1+1+(n1+2)+1)+j2:=by dsimp [j2];omega
      have same1 : texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j1 seed1=
          texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j2 seed2:=by
        rw [date1,texHierarchyPrimitiveRunAppendMaterial]
        change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j2 out1=_
        rw [seam1] <;> rfl
      rw [same1] at impossible
      by_cases within2 : j2<(n2+1+1+(n2+2)+1)
      · obtain ⟨_q,state⟩:=first2 j2 within2
        exact Sum.inl_ne_inr (state.symm.trans impossible)
      · let j3:=j2-(n2+1+1+(n2+2)+1)
        have date2 : j2=(n2+1+1+(n2+2)+1)+j3:=by dsimp [j3];omega
        have same2 : texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j2 seed2=
            texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j3 seed3:=by
          rw [date2,texHierarchyPrimitiveRunAppendMaterial]
          change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j3 out2=_
          rw [seam2] <;> rfl
        rw [same2] at impossible
        by_cases within3 : j3<(n3+1+1+(n3+2)+1)
        · obtain ⟨_q,state⟩:=first3 j3 within3
          exact Sum.inl_ne_inr (state.symm.trans impossible)
        · let j4:=j3-(n3+1+1+(n3+2)+1)
          have date3 : j3=(n3+1+1+(n3+2)+1)+j4:=by dsimp [j4];omega
          have same3 : texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j3 seed3=
              texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j4 seed4:=by
            rw [date3,texHierarchyPrimitiveRunAppendMaterial]
            change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j4 out3=_
            rw [seam3] <;> rfl
          rw [same3] at impossible
          have short : j4<(n4+1+1+(n4+2)+1):=by dsimp [paid,j4,j3,j2,j1] at *;omega
          obtain ⟨_q,state⟩:=first4 j4 short
          exact Sum.inl_ne_inr (state.symm.trans impossible)

end TwoTapes.Physical.Preparation
