module
public import WindowTexOriginalHierarchyPhysicalRigInputLoadedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual canonical ordinary cold configuration on ALL x.
Both old logical heads start at 0. The real physical base
addresses are separate from the ordinary logical coordinates. -/
def texHierarchyPhysicalCanonicalColdConfigurationMaterial (q a : Nat) (qp : 2<q) (ap : 2<a) (bits : List Bool):
    TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a):=
  ⟨⟨2,qp⟩,fun _=>0,fun z=>if z.1=0 then texHierarchyOrdinaryBinaryInputAtMaterial
    ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,ap⟩ bits z.2 else ⟨0,by omega⟩⟩

/-- Actual state-author final initializer, on the same fixed
fourteen-tape program. The original measured loaded cut
supplies every genuine field except the initial state marks,
which are authored by the real four fixed rows. No supplied
already-initialized frame is substituted. -/
theorem texHierarchyPhysicalRigInitializedMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)) (qp : 2<q) (ap : 2<a) (bits : List Bool)
    (c : TexHierarchyOrdinaryConfigurationMaterial 14 TexHierarchyPhysicalRigInputLoadedControlMaterial (Option Bool))
    (cut : Nat)
    (first : ∀ t<cut,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigInputLoadedTableMaterial) t c).state≠.inr (.inr (.inl 2)))
    (done : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigInputLoadedTableMaterial) cut c).state=.inr (.inr (.inl 2)))
    (description : let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigInputLoadedTableMaterial) cut c
      ; TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>mid.tape (0,z)) (mid.heads 0)
        (texHierarchyLabeledRowsFieldsMaterial (texHierarchyLabeledTableRowsMaterial T)))
    (descriptionHome : let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigInputLoadedTableMaterial) cut c
      ; mid.tape (0,mid.heads 0-1)=none)
    (width : let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigInputLoadedTableMaterial) cut c
      ; TexHierarchyPhysicalUnaryOperandMaterial mid 11 (mid.heads 11) a)
    (scratch : let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigInputLoadedTableMaterial) cut c
      ; ∀ i:Fin 14,2≤i.val → i.val≤8 → mid.tape (i,mid.heads i-1)=none)
    (stateHome : let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigInputLoadedTableMaterial) cut c
      ; mid.tape (1,mid.heads 1-1)=none)
    (workLeft : let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigInputLoadedTableMaterial) cut c
      ; TexHierarchyPhysicalEncodedTapeMaterial (a:=a) (fun z=>mid.tape (9,z)) (mid.heads 9)
        (texHierarchyOrdinaryBinaryInputAtMaterial ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,ap⟩ bits))
    (workRight : let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigInputLoadedTableMaterial) cut c
      ; ∀ z,mid.tape (10,z)=none):
    let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigInputLoadedTableMaterial) cut c
    let paid:=cut+1+4
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigInitializeTableMaterial)
      paid (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    let base : Fin 2 → Int:=fun i=>if i=0 then mid.heads 9 else mid.heads 10
    out.state=.inr 4 ∧ TexHierarchyPhysicalInterpreterFrameMaterial T base (texHierarchyPhysicalCanonicalColdConfigurationMaterial q a qp ap bits)
      (texHierarchyPhysicalPrefixProjectMaterial (p:=12) (r:=2) out) ∧
    (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigInitializeTableMaterial)
      t (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state≠.inr 4):=by
  intro mid paid out base
  let A:=texHierarchyPhysicalRigInputLoadedTableMaterial
  let B:=texHierarchyPhysicalInitialStateTableMaterial (1:Fin 14)
  have early : ∀ t<cut,texHierarchyPhysicalRigLoaderGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial A) t c).state=none:=by
    intro t ht
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial A) t c).state
    have absent : st≠.inr (.inr (.inl 2)):=first t ht
    change texHierarchyPhysicalRigLoaderGateMaterial st=none
    cases eq : st with
    | inl _=>rfl
    | inr rest=>
      cases rest with
      | inl _=>rfl
      | inr rest=>
        cases rest with
        | inr _=>rfl
        | inl j=>
          have neq : j≠2:=by intro same;exact absent (by rw [eq,same])
          simp [texHierarchyPhysicalRigLoaderGateMaterial,neq]
  have hit : texHierarchyPhysicalRigLoaderGateMaterial mid.state=some 0:=by
    rw [show mid.state=.inr (.inr (.inl 2)) from done]; rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 14 (Fin 5) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  obtain ⟨term,heads,state,echo,rightFirst⟩:=texHierarchyPhysicalInitialStateMaterial (1:Fin 14) next rfl stateHome
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial B) 4 next
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr final:=
    texHierarchyOrdinaryPhaseMeasuredMaterial A B texHierarchyPhysicalRigLoaderGateMaterial c cut 4 0 early hit
  have outHeads : out.heads=mid.heads:=by rw [actual];exact heads
  have held (i : Fin 14) (hi : i≠1) (z : Int) : out.tape (i,z)=mid.tape (i,z):=by
    rw [actual];exact echo i hi z
  let small:=texHierarchyPhysicalPrefixProjectMaterial (p:=12) (r:=2) out
  have frame : TexHierarchyPhysicalInterpreterFrameMaterial T base (texHierarchyPhysicalCanonicalColdConfigurationMaterial q a qp ap bits) small:=by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · have tapeEq : (fun z=>small.tape (0,z))=(fun z=>mid.tape (0,z)):=funext (held 0 (by decide))
      have headEq : small.heads 0=mid.heads 0:=congrFun outHeads 0
      rw [headEq,tapeEq];exact description
    · change out.tape (0,out.heads 0-1)=none
      rw [outHeads,held 0 (by decide)];exact descriptionHome
    · change TexHierarchyPhysicalUnaryOperandMaterial small 1 (small.heads 1) 2
      refine ⟨?_,?_,?_⟩
      · intro i hi;change out.tape (1,out.heads 1+Int.ofNat i)=some true;rw [actual];exact state.1 i hi
      · change out.tape (1,out.heads 1+Int.ofNat 2)=some false;rw [actual];exact state.2.1
      · change out.tape (1,out.heads 1-1)=none;rw [actual];exact state.2.2
    · change TexHierarchyPhysicalUnaryOperandMaterial out 11 (out.heads 11) a
      rw [outHeads]
      refine ⟨?_,?_,?_⟩
      · intro i hi;rw [held 11 (by decide)];exact width.1 i hi
      · rw [held 11 (by decide)];exact width.2.1
      · rw [held 11 (by decide)];exact width.2.2
    · intro i lo hi
      let j:=Fin.castAdd 2 i
      have ne : j≠1:=by
        intro eq
        have v:=congrArg Fin.val eq
        change i.val=1 at v
        omega
      change out.tape (j,out.heads j-1)=none
      rw [outHeads,held j ne]
      exact scratch j lo hi
    · change out.heads 9=texHierarchyPhysicalBlockAddressMaterial (base 0) a 0
      rw [outHeads]
      simp [base,texHierarchyPhysicalBlockAddressMaterial]
    · change out.heads 10=texHierarchyPhysicalBlockAddressMaterial (base 1) a 0
      rw [outHeads]
      simp [base,texHierarchyPhysicalBlockAddressMaterial]
    · have tapeEq : (fun z=>small.tape (9,z))=(fun z=>mid.tape (9,z)):=funext (held 9 (by decide))
      rw [tapeEq]
      change TexHierarchyPhysicalEncodedTapeMaterial (fun z=>mid.tape (9,z)) (mid.heads 9) _
      exact workLeft
    · intro z
      change TexHierarchyPhysicalEncodedSymbolMaterial (fun z=>out.tape (10,z)) (texHierarchyPhysicalBlockAddressMaterial (base 1) a z) 0
      refine ⟨fun i hi=>False.elim (Nat.not_lt_zero i hi),?_⟩
      change out.tape (10,texHierarchyPhysicalBlockAddressMaterial (base 1) a z+Int.ofNat 0)≠some true
      rw [held 10 (by decide),workRight]
      decide
  refine ⟨?_,frame,?_⟩
  · rw [actual];exact congrArg Sum.inr term
  · intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial A B texHierarchyPhysicalRigLoaderGateMaterial c cut 4 0 early hit
      (fun st=>st=4) (fun j hj=>rightFirst j hj) t ht) ⟨4,impossible,rfl⟩

end TwoTapes.Physical.Preparation
