module
public import WindowTexOriginalHierarchyPhysicalRigInitializedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalRigSetupPaidMaterial (a m n : Nat) (fields : List Nat):Nat :=
  texHierarchyPhysicalRigDescriptionPaidMaterial a m+1+texHierarchyPhysicalRigValidationPaidMaterial fields+
    1+texHierarchyPhysicalRigLoadPaidMaterial a n+1+4

/-- Entire physically selected initializer from the original
binary input, including literal prefix parsing, strict width
and row validation, copying ALL of x, returning both real
homes, and authoring the canonical state. The work tapes
are cold on the SAME input, and no attained frame is assumed. -/
theorem texHierarchyPhysicalRigActualInitializationMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)) (qp : 2<q) (ap : 2<a) (bits : List Bool)
    (c : TexHierarchyOrdinaryConfigurationMaterial 14 (Fin 3) (Option Bool)) (entry : c.state=0)
    (source : ∀ i,(hi:i<bits.length) → c.tape (12,c.heads 12+Int.ofNat i)=some bits[i])
    (sourceEnd : c.tape (12,c.heads 12+Int.ofNat bits.length)=none)
    (sourceHome : c.tape (12,c.heads 12-1)=none)
    (cold : ∀ i,i≠12 → ∀ z,c.tape (i,z)=none)
    (prefixMarks : ∀ i<a+1+(texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T)).length,
      c.tape (12,c.heads 12+Int.ofNat i)=some true)
    (prefixEnd : c.tape (12,c.heads 12+Int.ofNat (a+1+(texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T)).length))=some false)
    (headerMarks : ∀ i<a,c.tape (12,c.heads 12+Int.ofNat (a+1+(texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T)).length+1)+Int.ofNat i)=some true)
    (headerEnd : c.tape (12,c.heads 12+Int.ofNat (a+1+(texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T)).length+1)+Int.ofNat a)=some false)
    (payloadRead : ∀ i,(hi:i<(texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T)).length) →
      c.tape (12,c.heads 12+Int.ofNat (a+1+(texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T)).length+1)+Int.ofNat (a+1+i))=
        some (texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T))[i]):
    let payload:=texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T)
    let fields:=texHierarchyLabeledRowsFieldsMaterial (texHierarchyLabeledTableRowsMaterial T)
    let m:=a+1+payload.length
    let paid:=texHierarchyPhysicalRigSetupPaidMaterial a m bits.length fields
    let descSeed : TexHierarchyOrdinaryConfigurationMaterial 14 TexHierarchyPhysicalRigDescriptionControlMaterial (Option Bool):=
      texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl
        (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c)))
    let seed : TexHierarchyOrdinaryConfigurationMaterial 14 TexHierarchyPhysicalRigInitializeControlMaterial (Option Bool):=
      texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl descSeed))
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigInitializeTableMaterial) paid seed
    ∃ base : Fin 2 → Int,
      out.state=.inr 4 ∧ TexHierarchyPhysicalInterpreterFrameMaterial T base
        (texHierarchyPhysicalCanonicalColdConfigurationMaterial q a qp ap bits)
        (texHierarchyPhysicalPrefixProjectMaterial (p:=12) (r:=2) out) ∧
      (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigInitializeTableMaterial) t seed).state≠.inr 4):=by
  intro payload fields m paid descSeed seed out
  let cD : TexHierarchyOrdinaryConfigurationMaterial 14 TexHierarchyPhysicalRigDescriptionValidatedControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl descSeed
  let dPaid:=texHierarchyPhysicalRigDescriptionPaidMaterial a m+1+texHierarchyPhysicalRigValidationPaidMaterial fields
  let dOut:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigDescriptionValidatedTableMaterial) dPaid cD
  obtain ⟨done,d12,d0,d11,chart,home,width,src,park,echo,first⟩:=texHierarchyPhysicalRigDescriptionValidatedMaterial T
    (by omega) c entry prefixMarks prefixEnd headerMarks headerEnd payloadRead sourceHome
    (cold 13 (by decide) _) (cold 11 (by decide) _)
  have source' : ∀ i,(hi:i<bits.length) → dOut.tape (12,dOut.heads 12+Int.ofNat i)=some bits[i]:=by
    intro i hi;rw [d12,src];exact source i hi
  have end' : dOut.tape (12,dOut.heads 12+Int.ofNat bits.length)=none:=by rw [d12,src];exact sourceEnd
  have home' : dOut.tape (12,dOut.heads 12-1)=none:=by rw [d12,src];exact sourceHome
  have coldWork : ∀ z,dOut.tape (9,z)=none:=fun z=>(echo 9 (by decide) (by decide) z).trans (cold 9 (by decide) z)
  obtain ⟨loadDone,loadHeads,work,loadEcho,loadFirst⟩:=texHierarchyPhysicalRigInputLoadedMaterial a (by omega) bits cD dPaid
    first done source' end' home' width coldWork
  let lPaid:=dPaid+1+texHierarchyPhysicalRigLoadPaidMaterial a bits.length
  let cL : TexHierarchyOrdinaryConfigurationMaterial 14 TexHierarchyPhysicalRigInputLoadedControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl cD
  let lOut:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigInputLoadedTableMaterial) lPaid cL
  have newDesc : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>lOut.tape (0,z)) (lOut.heads 0) fields:=by
    have head : lOut.heads 0=dOut.heads 0:=congrFun loadHeads 0
    have tape : (fun z=>lOut.tape (0,z))=(fun z=>dOut.tape (0,z)):=funext (loadEcho 0 (by decide))
    rw [head,tape];exact chart
  have newHome : lOut.tape (0,lOut.heads 0-1)=none:=by rw [loadHeads,loadEcho 0 (by decide)];exact home
  have newWidth : TexHierarchyPhysicalUnaryOperandMaterial lOut 11 (lOut.heads 11) a:=by
    rw [loadHeads]
    refine ⟨?_,?_,?_⟩
    · intro i hi;rw [loadEcho 11 (by decide)];exact width.1 i hi
    · rw [loadEcho 11 (by decide)];exact width.2.1
    · rw [loadEcho 11 (by decide)];exact width.2.2
  have scratch : ∀ i:Fin 14,2≤i.val → i.val≤8 → lOut.tape (i,lOut.heads i-1)=none:=by
    intro i lo hi
    have ne9 : i≠9:=by intro eq;subst i;omega
    have ne12 : i≠12:=by intro eq;subst i;omega
    rw [loadHeads,loadEcho i ne9,echo i (by omega) (by omega)]
    exact cold i ne12 _
  have stateHome : lOut.tape (1,lOut.heads 1-1)=none:=by
    rw [loadHeads,loadEcho 1 (by decide),echo 1 (by decide) (by decide)]
    exact cold 1 (by decide) _
  have rightCold : ∀ z,lOut.tape (10,z)=none:=by
    intro z;rw [loadEcho 10 (by decide),echo 10 (by decide) (by decide)];exact cold 10 (by decide) z
  have leftWork : TexHierarchyPhysicalEncodedTapeMaterial (a:=a) (fun z=>lOut.tape (9,z)) (lOut.heads 9)
      (texHierarchyOrdinaryBinaryInputAtMaterial ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,ap⟩ bits):=by
    rw [loadHeads];exact work
  obtain ⟨term,frame,finalFirst⟩:=texHierarchyPhysicalRigInitializedMaterial T qp ap bits cL lPaid loadFirst loadDone
    newDesc newHome newWidth scratch stateHome leftWork rightCold
  exact ⟨_,term,frame,finalFirst⟩

end TwoTapes.Physical.Preparation
