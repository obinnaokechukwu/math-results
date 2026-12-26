module
public import WindowTexOriginalHierarchyPhysicalWriteThreeRowsMaterial
public import WindowTexOriginalHierarchyPhysicalLambdaFrameMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual currently selected scratch field is written into
the corresponding state/working-block destination. Every
other physical address is untouched, all heads restored, and
the actual one index-advance seam is included. -/
theorem texHierarchyPhysicalWriteThreeFieldMaterial (j : Fin 3) (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 4) (Option Bool)) (mode : c.state=0)
    (field : TexHierarchyPhysicalUnaryOperandMaterial c (texHierarchyPhysicalWriteSourceMaterial j)
      (c.heads (texHierarchyPhysicalWriteSourceMaterial j)) n) :
    let _s:=texHierarchyPhysicalWriteSourceMaterial j
    let d:=texHierarchyPhysicalWriteTargetMaterial j
    let seed:=texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalWriteThreeRetagMaterial j) c
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalWriteThreeTableMaterial) (2*n+2+1) seed
    out.state=texHierarchyPhysicalWriteThreeNextMaterial j ∧ out.heads=c.heads ∧
    (∀ i<n,out.tape (d,c.heads d+Int.ofNat i)=some true) ∧
    out.tape (d,c.heads d+Int.ofNat n)=some false ∧
    (∀ z,z<c.heads d∨c.heads d+Int.ofNat n<z → out.tape (d,z)=c.tape (d,z)) ∧
    (∀ i,i≠d → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<2*n+2+1,∃ q,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalWriteThreeTableMaterial) t seed).state=.inl (j,q)) :=by
  intro s d seed out
  let T:=texHierarchyPhysicalWriteLocalTableMaterial j
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (2*n+2) c
  have apart : s≠d:=by
    have values : ∀ i : Fin 3,i=0∨i=1∨i=2:=by decide
    rcases values j with eq|eq|eq <;> subst j <;> decide
  have delimiter : c.tape (s,c.heads s+Int.ofNat n)≠some true:=by rw [field.2.1];decide
  have sentinel : c.tape (s,c.heads s-1)≠some true:=by rw [field.2.2];decide
  obtain ⟨done,heads,_source,marks,endMark,ext,echo,first⟩:=texHierarchyPhysicalBlockCopyLiftedMaterial
    s d apart 0 n c mode field.1 delimiter sentinel
  have prefixEq:=texHierarchyPhysicalWriteThreePrefixMaterial j c (2*n+2) first
  have actual : out=⟨texHierarchyPhysicalWriteThreeNextMaterial j,mid.heads,mid.tape⟩:=by
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalWriteThreeTableMaterial)
      (2*n+2+1) seed=_
    rw [texHierarchyPrimitiveRunAppendMaterial,prefixEq]
    exact texHierarchyPhysicalWriteThreeTerminalMaterial j mid done
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [actual]
  · rw [actual];exact heads
  · intro i hi;rw [actual];exact marks i hi
  · rw [actual];exact endMark
  · intro z hz;rw [actual];exact ext z hz
  · intro i hi z;rw [actual];exact echo i hi z
  · intro t ht
    have prior : t≤2*n+2:=by omega
    have same:=texHierarchyPhysicalWriteThreePrefixMaterial j c t (fun i hi=>first i (Nat.lt_of_lt_of_le hi prior))
    exact ⟨(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state,congrArg (fun x=>x.state) same⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation

/-- Actual application of the three selected physical payload
values: next state counter, new left symbol, new right symbol.
The fixed table copies them to the state and the two work
blocks, leaves every exterior cell outside the actual changed
prefixes untouched, restores all heads, and reaches its actual
terminal for the first time. -/
theorem texHierarchyPhysicalWriteThreeWholeMaterial (n0 n1 n2 : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 4) (Option Bool)) (mode : c.state=0)
    (field0 : TexHierarchyPhysicalUnaryOperandMaterial c 4 (c.heads 4) n0)
    (field1 : TexHierarchyPhysicalUnaryOperandMaterial c 5 (c.heads 5) n1)
    (field2 : TexHierarchyPhysicalUnaryOperandMaterial c 6 (c.heads 6) n2) :
    let seed:=texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalWriteThreeRetagMaterial 0) c
    let paid:=(2*n0+2+1)+(2*n1+2+1)+(2*n2+2+1)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalWriteThreeTableMaterial) paid seed
    out.state=.inr () ∧ out.heads=c.heads ∧
    ((∀ j<n0,out.tape (1,c.heads 1+Int.ofNat j)=some true) ∧
      out.tape (1,c.heads 1+Int.ofNat n0)=some false ∧
      ∀ z,z<c.heads 1∨c.heads 1+Int.ofNat n0<z → out.tape (1,z)=c.tape (1,z)) ∧
    ((∀ j<n1,out.tape (9,c.heads 9+Int.ofNat j)=some true) ∧
      out.tape (9,c.heads 9+Int.ofNat n1)=some false ∧
      ∀ z,z<c.heads 9∨c.heads 9+Int.ofNat n1<z → out.tape (9,z)=c.tape (9,z)) ∧
    ((∀ j<n2,out.tape (10,c.heads 10+Int.ofNat j)=some true) ∧
      out.tape (10,c.heads 10+Int.ofNat n2)=some false ∧
      ∀ z,z<c.heads 10∨c.heads 10+Int.ofNat n2<z → out.tape (10,z)=c.tape (10,z)) ∧
    (∀ i,i≠1 → i≠9 → i≠10 → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalWriteThreeTableMaterial) t seed).state≠.inr ()):=by
  intro seed paid out
  let T:=texHierarchyPhysicalWriteThreeTableMaterial
  let c0:=c
  let seed0:=texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalWriteThreeRetagMaterial 0) c0
  let out0:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (2*n0+2+1) seed0
  obtain ⟨done0,head0,marks0,end0,ext0,echo0,first0⟩:=texHierarchyPhysicalWriteThreeFieldMaterial 0 n0 c0 mode field0
  let c1 : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 4) (Option Bool):=⟨0,out0.heads,out0.tape⟩
  have seam0 : out0=texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalWriteThreeRetagMaterial 1) c1:=by
    apply texHierarchyOrdinaryConfigurationExtMaterial
    · exact done0
    · rfl
    · rfl
  have ready1 : TexHierarchyPhysicalUnaryOperandMaterial c1 5 (c1.heads 5) n1:=by
    have h : c1.heads=c.heads:=head0
    rw [h]
    refine ⟨?_,?_,?_⟩
    · intro r hr;exact (echo0 5 (by decide) _).trans (field1.1 r hr)
    · exact (echo0 5 (by decide) _).trans (field1.2.1)
    · exact (echo0 5 (by decide) _).trans (field1.2.2)
  let seed1:=texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalWriteThreeRetagMaterial 1) c1
  let out1:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (2*n1+2+1) seed1
  obtain ⟨done1,head1,marks1,end1,ext1,echo1,first1⟩:=texHierarchyPhysicalWriteThreeFieldMaterial 1 n1 c1 rfl ready1
  let c2 : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 4) (Option Bool):=⟨0,out1.heads,out1.tape⟩
  have seam1 : out1=texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalWriteThreeRetagMaterial 2) c2:=by
    apply texHierarchyOrdinaryConfigurationExtMaterial
    · exact done1
    · rfl
    · rfl
  have ready2 : TexHierarchyPhysicalUnaryOperandMaterial c2 6 (c2.heads 6) n2:=by
    have h : c2.heads=c.heads:=head1.trans head0
    rw [h]
    refine ⟨?_,?_,?_⟩
    · intro r hr;exact ((echo1 6 (by decide) _).trans (echo0 6 (by decide) _)).trans (field2.1 r hr)
    · exact ((echo1 6 (by decide) _).trans (echo0 6 (by decide) _)).trans (field2.2.1)
    · exact ((echo1 6 (by decide) _).trans (echo0 6 (by decide) _)).trans (field2.2.2)
  let seed2:=texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalWriteThreeRetagMaterial 2) c2
  let out2:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (2*n2+2+1) seed2
  obtain ⟨done2,head2,marks2,end2,ext2,echo2,first2⟩:=texHierarchyPhysicalWriteThreeFieldMaterial 2 n2 c2 rfl ready2
  have actual : out=out2:=by
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid seed=out2
    have date : paid=(2*n0+2+1)+((2*n1+2+1)+(2*n2+2+1)):=by dsimp [paid];omega
    rw [date,texHierarchyPrimitiveRunAppendMaterial]
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) ((2*n1+2+1)+(2*n2+2+1)) out0=out2
    rw [seam0,texHierarchyPrimitiveRunAppendMaterial]
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (2*n2+2+1) out1=out2
    rw [seam1] <;> rfl
  have finalHead : out.heads=c.heads:=by rw [actual];exact head2.trans (head1.trans head0)
  have newTape0 (z : Int) : out.tape (1,z)=out0.tape (1,z):=by
    rw [actual]
    exact (echo2 1 (by decide) z).trans (echo1 1 (by decide) z)
  have oldTape0 (z : Int) : c0.tape (1,z)=c.tape (1,z):=rfl
  have result0 : (∀ j<n0,out.tape (1,c.heads 1+Int.ofNat j)=some true) ∧
      out.tape (1,c.heads 1+Int.ofNat n0)=some false ∧
      ∀ z,z<c.heads 1∨c.heads 1+Int.ofNat n0<z → out.tape (1,z)=c.tape (1,z):=by
    refine ⟨?_,?_,?_⟩
    · intro j hj
      rw [newTape0]
      exact marks0 j hj
    · rw [newTape0]
      exact end0
    · intro z hz
      have outside : z<c0.heads 1∨c0.heads 1+Int.ofNat n0<z:=hz
      exact (newTape0 z).trans ((ext0 z outside).trans (oldTape0 z))
  have headEq1 : c1.heads=c.heads:=head0
  have newTape1 (z : Int) : out.tape (9,z)=out1.tape (9,z):=by
    rw [actual]
    exact echo2 9 (by decide) z
  have oldTape1 (z : Int) : c1.tape (9,z)=c.tape (9,z):=echo0 9 (by decide) z
  have result1 : (∀ j<n1,out.tape (9,c.heads 9+Int.ofNat j)=some true) ∧
      out.tape (9,c.heads 9+Int.ofNat n1)=some false ∧
      ∀ z,z<c.heads 9∨c.heads 9+Int.ofNat n1<z → out.tape (9,z)=c.tape (9,z):=by
    refine ⟨?_,?_,?_⟩
    · intro j hj
      rw [newTape1,←headEq1]
      exact marks1 j hj
    · rw [newTape1,←headEq1]
      exact end1
    · intro z hz
      have outside : z<c1.heads 9∨c1.heads 9+Int.ofNat n1<z:=by rw [headEq1];exact hz
      exact (newTape1 z).trans ((ext1 z outside).trans (oldTape1 z))
  have headEq2 : c2.heads=c.heads:=head1.trans head0
  have newTape2 (z : Int) : out.tape (10,z)=out2.tape (10,z):=by
    rw [actual]
  have oldTape2 (z : Int) : c2.tape (10,z)=c.tape (10,z):=(echo1 10 (by decide) z).trans (echo0 10 (by decide) z)
  have result2 : (∀ j<n2,out.tape (10,c.heads 10+Int.ofNat j)=some true) ∧
      out.tape (10,c.heads 10+Int.ofNat n2)=some false ∧
      ∀ z,z<c.heads 10∨c.heads 10+Int.ofNat n2<z → out.tape (10,z)=c.tape (10,z):=by
    refine ⟨?_,?_,?_⟩
    · intro j hj
      rw [newTape2,←headEq2]
      exact marks2 j hj
    · rw [newTape2,←headEq2]
      exact end2
    · intro z hz
      have outside : z<c2.heads 10∨c2.heads 10+Int.ofNat n2<z:=by rw [headEq2];exact hz
      exact (newTape2 z).trans ((ext2 z outside).trans (oldTape2 z))
  refine ⟨?_,finalHead,result0,result1,result2,?_,?_⟩
  · rw [actual];exact done2
  · intro i a b d z
    rw [actual]
    exact (echo2 i d z).trans ((echo1 i b z).trans (echo0 i a z))
  · intro t ht impossible
    by_cases first : t<(2*n0+2+1)
    · obtain ⟨_q,st⟩:=first0 t first
      exact Sum.inl_ne_inr (st.symm.trans impossible)
    · by_cases second : t<(2*n0+2+1)+(2*n1+2+1)
      · let j:=t-(2*n0+2+1)
        have date : t=(2*n0+2+1)+j:=by dsimp [j];omega
        have short : j<(2*n1+2+1):=by dsimp [j];omega
        have eq : texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed=
            texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j seed1:=by
          rw [date,texHierarchyPrimitiveRunAppendMaterial]
          change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j out0=_
          rw [seam0] <;> rfl
        rw [eq] at impossible
        obtain ⟨_q,st⟩:=first1 j short
        exact Sum.inl_ne_inr (st.symm.trans impossible)
      · let j:=t-((2*n0+2+1)+(2*n1+2+1))
        have date : t=(2*n0+2+1)+((2*n1+2+1)+j):=by dsimp [j];omega
        have short : j<(2*n2+2+1):=by dsimp [paid,j] at *;omega
        have eq : texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed=
            texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j seed2:=by
          rw [date,texHierarchyPrimitiveRunAppendMaterial]
          change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) ((2*n1+2+1)+j) out0=_
          rw [seam0,texHierarchyPrimitiveRunAppendMaterial]
          change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j out1=_
          rw [seam1] <;> rfl
        rw [eq] at impossible
        obtain ⟨_q,st⟩:=first2 j short
        exact Sum.inl_ne_inr (st.symm.trans impossible)

end TwoTapes.Physical.Preparation
