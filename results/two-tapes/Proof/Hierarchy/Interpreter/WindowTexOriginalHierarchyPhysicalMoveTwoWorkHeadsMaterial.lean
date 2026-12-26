module
public import WindowTexOriginalHierarchyPhysicalBlockMotionAnyFirstMaterial
public import WindowTexOriginalHierarchyPhysicalLambdaFrameMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

abbrev TexHierarchyPhysicalBlockMotionControlMaterial := (Fin 4⊕TwoTapes.StagedDecoder.Motion)⊕(TwoTapes.StagedDecoder.Motion×Fin 3)

def texHierarchyPhysicalMoveTwoWorkGateMaterial (st : TexHierarchyPhysicalBlockMotionControlMaterial) :
    Option TexHierarchyPhysicalBlockMotionControlMaterial :=
  match st with
  | .inr (_,q)=>if q=2 then some (.inl (.inl 0)) else none
  | _=>none

def texHierarchyPhysicalMoveTwoWorkHeadsTableMaterial :
    TexHierarchyOrdinaryTableMaterial 12 (TexHierarchyPhysicalBlockMotionControlMaterial⊕TexHierarchyPhysicalBlockMotionControlMaterial) (Option Bool) :=
  texHierarchyOrdinaryPhaseTableMaterial (texHierarchyPhysicalBlockMotionTableMaterial 7 11 9)
    (texHierarchyPhysicalBlockMotionTableMaterial 8 11 10) texHierarchyPhysicalMoveTwoWorkGateMaterial

/-- Both true selected motion payloads are physically decoded
and applied to the two encoded working heads. The common
actual width counter and both motion counters are restored,
all tapes retain their exact cells, and the actual final
terminal cannot have appeared at a strict earlier date. -/
theorem texHierarchyPhysicalMoveTwoWorkHeadsMaterial (n : Nat) (m0 m1 : TwoTapes.StagedDecoder.Motion)
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 4⊕TwoTapes.StagedDecoder.Motion) (Option Bool))
    (mode : c.state=.inl 0)
    (code0 : TexHierarchyPhysicalUnaryOperandMaterial c 7 (c.heads 7) (texActualOriginalMotionFinEquivMaterial m0).val)
    (code1 : TexHierarchyPhysicalUnaryOperandMaterial c 8 (c.heads 8) (texActualOriginalMotionFinEquivMaterial m1).val)
    (width : TexHierarchyPhysicalUnaryOperandMaterial c 11 (c.heads 11) n) :
    let leftPaid:=texHierarchyPhysicalMotionDecodePaidMaterial m0+1+(2*n+2)
    let rightPaid:=texHierarchyPhysicalMotionDecodePaidMaterial m1+1+(2*n+2)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalMoveTwoWorkHeadsTableMaterial)
      (leftPaid+1+rightPaid) (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))
    out.state=.inr (.inr (m1,2)) ∧ out.heads 9=c.heads 9+Int.ofNat n*m0.offset ∧
    out.heads 10=c.heads 10+Int.ofNat n*m1.offset ∧
    (∀ i,i≠9 → i≠10 → out.heads i=c.heads i) ∧ out.tape=c.tape ∧
    (∀ t<leftPaid+1+rightPaid,∀ m,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalMoveTwoWorkHeadsTableMaterial)
      t (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))).state≠.inr (.inr (m,2))) :=by
  intro leftPaid rightPaid out
  let T:=texHierarchyPhysicalBlockMotionTableMaterial (7:Fin 12) 11 9
  let U:=texHierarchyPhysicalBlockMotionTableMaterial (8:Fin 12) 11 10
  let seed : TexHierarchyOrdinaryConfigurationMaterial 12 TexHierarchyPhysicalBlockMotionControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl c
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) leftPaid seed
  obtain ⟨done,_h7,h11,h9,parked,echo,_first⟩:=texHierarchyPhysicalBlockMotionMaterial (7:Fin 12) 11 9
    (by decide) (by decide) (by decide) n m0 c mode code0.1 code0.2.1 width.1 width.2.1 width.2.2
  have first:=texHierarchyPhysicalBlockMotionAnyFirstMaterial (7:Fin 12) 11 9
    (by decide) (by decide) (by decide) n m0 c mode code0.1 code0.2.1 width.1 width.2.1 width.2.2
  have early : ∀ t<leftPaid,texHierarchyPhysicalMoveTwoWorkGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state=none:=by
    intro t ht
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state
    have absent : ∀ m,st≠.inr (m,2):=first t ht
    change texHierarchyPhysicalMoveTwoWorkGateMaterial st=none
    cases eq : st with
    | inl _=>rfl
    | inr pair=>
      rcases pair with ⟨m,j⟩
      have neq : j≠2:=by intro same;exact absent m (by rw [eq,same])
      simp [texHierarchyPhysicalMoveTwoWorkGateMaterial,neq]
  have hit : texHierarchyPhysicalMoveTwoWorkGateMaterial mid.state=some (.inl (.inl 0)):=by
    have state : mid.state=.inr (m0,2):=done
    rw [state]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 4⊕TwoTapes.StagedDecoder.Motion) (Option Bool):=⟨.inl 0,mid.heads,mid.tape⟩
  have nextTape : next.tape=c.tape:=echo
  have next8 : next.heads 8=c.heads 8:=parked 8 (by decide) (by decide)
  have next11 : next.heads 11=c.heads 11:=h11
  have next10 : next.heads 10=c.heads 10:=parked 10 (by decide) (by decide)
  have nextCode : TexHierarchyPhysicalUnaryOperandMaterial next 8 (next.heads 8) (texActualOriginalMotionFinEquivMaterial m1).val:=by
    rw [next8]
    refine ⟨?_,?_,?_⟩
    · intro i hi;rw [nextTape];exact code1.1 i hi
    · rw [nextTape];exact code1.2.1
    · rw [nextTape];exact code1.2.2
  have nextWidth : TexHierarchyPhysicalUnaryOperandMaterial next 11 (next.heads 11) n:=by
    rw [next11]
    refine ⟨?_,?_,?_⟩
    · intro i hi;rw [nextTape];exact width.1 i hi
    · rw [nextTape];exact width.2.1
    · rw [nextTape];exact width.2.2
  obtain ⟨term,_h8,last11,last10,lastParked,held,_rightFirst⟩:=texHierarchyPhysicalBlockMotionMaterial (8:Fin 12) 11 10
    (by decide) (by decide) (by decide) n m1 next rfl nextCode.1 nextCode.2.1 nextWidth.1 nextWidth.2.1 nextWidth.2.2
  have rightFirst:=texHierarchyPhysicalBlockMotionAnyFirstMaterial (8:Fin 12) 11 10
    (by decide) (by decide) (by decide) n m1 next rfl nextCode.1 nextCode.2.1 nextWidth.1 nextWidth.2.1 nextWidth.2.2
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) rightPaid (texHierarchyOrdinaryRetagMaterial Sum.inl next)):=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalMoveTwoWorkGateMaterial seed leftPaid rightPaid
      (.inl (.inl 0)) early hit
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [actual];exact congrArg Sum.inr term
  · rw [actual];exact (lastParked 9 (by decide) (by decide)).trans h9
  · rw [actual];exact last10.trans (congrArg (fun x=>x+Int.ofNat n*m1.offset) next10)
  · intro i a b
    rw [actual]
    by_cases atWidth : i=11
    · subst i;exact last11.trans next11
    · exact (lastParked i atWidth b).trans (parked i atWidth a)
  · rw [actual];exact held.trans echo
  · intro t ht m impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalMoveTwoWorkGateMaterial seed leftPaid rightPaid
      (.inl (.inl 0)) early hit (fun st=>∃ d,st=.inr (d,2)) (fun j hj h=>by
        obtain ⟨d,eq⟩:=h
        exact rightFirst j hj d eq) t ht) ⟨.inr (m,2),impossible,m,rfl⟩

end TwoTapes.Physical.Preparation
