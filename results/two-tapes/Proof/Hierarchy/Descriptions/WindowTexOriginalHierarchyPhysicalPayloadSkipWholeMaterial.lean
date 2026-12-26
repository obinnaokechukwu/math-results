module
public import WindowTexOriginalHierarchyPhysicalPayloadSkipFieldMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryHeaderMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyUnaryFieldsLengthMaterial : List Nat→Nat
  | []=>0
  | n::ns=>n+1+texHierarchyUnaryFieldsLengthMaterial ns

/-- The actual contiguous unary fields on the physical tape;
each has its own real zero delimiter. This chart is checked at
physical addresses and not inferred from a logical field list. -/
def TexHierarchyUnaryFieldsTapeChartMaterial (tape : Int→Option Bool):Int→List Nat→Prop
  | _,[]=>True
  | z,n::ns=>
    (∀ i<n,tape (z+Int.ofNat i)=some true) ∧ tape (z+Int.ofNat n)=some false ∧
    TexHierarchyUnaryFieldsTapeChartMaterial tape (z+Int.ofNat n+1) ns

/-- Exactly one actual step per binary field cell in a rejected
row payload. The finite count increments only at actual zeros.
All tapes and all other physical heads remain unchanged. -/
theorem texHierarchyPhysicalPayloadSkipFieldsMaterial {p : Nat} (tableHead : Fin p)
    (fields : List Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 7) (Option Bool))
    (room : c.state.val+fields.length≤5)
    (chart : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>c.tape (tableHead,z)) (c.heads tableHead) fields):
    let out:=texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalPayloadSkipTableMaterial tableHead))
      (texHierarchyUnaryFieldsLengthMaterial fields) c
    out.state.val=c.state.val+fields.length ∧
    out.heads tableHead=c.heads tableHead+Int.ofNat (texHierarchyUnaryFieldsLengthMaterial fields) ∧
    (∀ i,i≠tableHead → out.heads i=c.heads i) ∧ out.tape=c.tape :=by
  induction fields generalizing c with
  | nil=>
    intro out
    exact ⟨(Nat.add_zero _).symm,(Int.add_zero _).symm,fun _ _=>rfl,rfl⟩
  | cons n ns ih=>
    intro out
    have live : c.state.val<5:=by simp only [List.length_cons] at room;omega
    change (∀ i<n,c.tape (tableHead,c.heads tableHead+Int.ofNat i)=some true) ∧
      c.tape (tableHead,c.heads tableHead+Int.ofNat n)=some false ∧
      TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>c.tape (tableHead,z)) (c.heads tableHead+Int.ofNat n+1) ns at chart
    obtain ⟨marks,delimiter,tail⟩:=chart
    let step:=texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalPayloadSkipTableMaterial tableHead)
    let mid:=texHierarchyPrimitiveRunMaterial step (n+1) c
    obtain ⟨mode,head,parked,echo⟩:=texHierarchyPhysicalPayloadSkipFieldMaterial tableHead n c live marks delimiter
    have tailRoom : mid.state.val+ns.length≤5:=by rw [mode];simp only [List.length_cons] at room;omega
    have tailChart : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>mid.tape (tableHead,z)) (mid.heads tableHead) ns:=by
      rw [echo,head]
      exact tail
    obtain ⟨endMode,endHead,endParked,endTape⟩:=ih mid tailRoom tailChart
    have reached : out=texHierarchyPrimitiveRunMaterial step (texHierarchyUnaryFieldsLengthMaterial ns) mid:=
      texHierarchyPrimitiveRunAppendMaterial step (n+1) (texHierarchyUnaryFieldsLengthMaterial ns) c
    rw [reached]
    refine ⟨?_,?_,?_,endTape.trans echo⟩
    · rw [endMode,mode]
      simp only [List.length_cons]
      omega
    · rw [endHead,head]
      change c.heads tableHead+Int.ofNat n+1+Int.ofNat (texHierarchyUnaryFieldsLengthMaterial ns)=
        c.heads tableHead+Int.ofNat (n+1+texHierarchyUnaryFieldsLengthMaterial ns)
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
      omega
    · intro i other
      exact (endParked i other).trans (parked i other)

/-- The fixed five-field payload skip enters its real terminal
after exactly the encoded payload length, not after a numerical
jump to the next row. -/
theorem texHierarchyPhysicalPayloadSkipWholeMaterial {p : Nat} (tableHead : Fin p)
    (fields : List Nat) (five : fields.length=5)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 7) (Option Bool))
    (mode : c.state=0)
    (chart : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>c.tape (tableHead,z)) (c.heads tableHead) fields):
    let out:=texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalPayloadSkipTableMaterial tableHead))
      (texHierarchyUnaryFieldsLengthMaterial fields) c
    out.state=5 ∧ out.heads tableHead=c.heads tableHead+Int.ofNat (texHierarchyUnaryFieldsLengthMaterial fields) ∧
    (∀ i,i≠tableHead → out.heads i=c.heads i) ∧ out.tape=c.tape :=by
  intro out
  have room : c.state.val+fields.length≤5:=by rw [mode,five];decide
  obtain ⟨done,head,parked,echo⟩:=texHierarchyPhysicalPayloadSkipFieldsMaterial tableHead fields c room chart
  have final : out.state.val=5:=done.trans (by simp [mode,five])
  exact ⟨Fin.ext final,head,parked,echo⟩

end TwoTapes.Physical.Preparation
