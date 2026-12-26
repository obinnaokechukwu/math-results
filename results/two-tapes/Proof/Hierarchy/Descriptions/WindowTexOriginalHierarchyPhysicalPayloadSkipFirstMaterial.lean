module
public import WindowTexOriginalHierarchyPhysicalPayloadSkipWholeMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

theorem texHierarchyUnaryFieldsLengthAppendMaterial (left right : List Nat):
    texHierarchyUnaryFieldsLengthMaterial (left++right)=
      texHierarchyUnaryFieldsLengthMaterial left+texHierarchyUnaryFieldsLengthMaterial right :=by
  induction left with
  | nil=>simp [texHierarchyUnaryFieldsLengthMaterial]
  | cons n ns ih=>
    simp only [List.cons_append,texHierarchyUnaryFieldsLengthMaterial,ih]
    omega

/-- Exact split of two physically consecutive unary-field
charts. The second chart starts at the real binary cell just
after every mark and delimiter of the first chart. -/
theorem texHierarchyUnaryFieldsChartAppendMaterial (tape : Int→Option Bool) (start : Int)
    (left right : List Nat):
    TexHierarchyUnaryFieldsTapeChartMaterial tape start (left++right)↔
    TexHierarchyUnaryFieldsTapeChartMaterial tape start left ∧
    TexHierarchyUnaryFieldsTapeChartMaterial tape (start+Int.ofNat (texHierarchyUnaryFieldsLengthMaterial left)) right :=by
  induction left generalizing start with
  | nil=>simp [TexHierarchyUnaryFieldsTapeChartMaterial,texHierarchyUnaryFieldsLengthMaterial]
  | cons n ns ih=>
    have address : start+Int.ofNat n+1+Int.ofNat (texHierarchyUnaryFieldsLengthMaterial ns)=
        start+Int.ofNat (n+1+texHierarchyUnaryFieldsLengthMaterial ns):=by
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
      omega
    change ((∀ i<n,tape (start+Int.ofNat i)=some true) ∧ tape (start+Int.ofNat n)=some false ∧
      TexHierarchyUnaryFieldsTapeChartMaterial tape (start+Int.ofNat n+1) (ns++right))↔
      ((∀ i<n,tape (start+Int.ofNat i)=some true) ∧ tape (start+Int.ofNat n)=some false ∧
      TexHierarchyUnaryFieldsTapeChartMaterial tape (start+Int.ofNat n+1) ns) ∧
      TexHierarchyUnaryFieldsTapeChartMaterial tape (start+Int.ofNat (n+1+texHierarchyUnaryFieldsLengthMaterial ns)) right
    rw [ih (start+Int.ofNat n+1),address]
    constructor
    · rintro ⟨ones,delimiter,first,second⟩
      exact ⟨⟨ones,delimiter,first⟩,second⟩
    · rintro ⟨⟨ones,delimiter,first⟩,second⟩
      exact ⟨ones,delimiter,first,second⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation

theorem texHierarchyPhysicalPayloadSkipDoneAbsorbsMaterial {p : Nat} (tableHead : Fin p)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 7) (Option Bool))
    (done : c.state=5) (t : Nat):
    (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalPayloadSkipTableMaterial tableHead)) t c).state=5 :=by
  induction t generalizing c with
  | zero=>exact done
  | succ t ih=>
    let next:=texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalPayloadSkipTableMaterial tableHead) c
    have held : next.state=5:=by
      change (texHierarchyPhysicalPayloadSkipTableMaterial tableHead c.state (texHierarchyOrdinaryScanMaterial c)).state=5
      rw [done]
      rfl
    exact ih next held

/-- Every strict prefix of a measured five-field payload skip
is not the actual count-five terminal. The proof reaches the
measured four delimiters and final field's marked prefix (still
count four), then uses actual terminal absorption to exclude
any earlier count-five state. -/
theorem texHierarchyPhysicalPayloadSkipFirstMaterial {p : Nat} (tableHead : Fin p)
    (front : List Nat) (four : front.length=4) (last : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 7) (Option Bool))
    (mode : c.state=0)
    (chart : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>c.tape (tableHead,z)) (c.heads tableHead) (front++[last]))
    (t : Nat) (within : t<texHierarchyUnaryFieldsLengthMaterial (front++[last])):
    (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalPayloadSkipTableMaterial tableHead)) t c).state≠5 :=by
  intro impossible
  let step:=texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalPayloadSkipTableMaterial tableHead)
  let frontPaid:=texHierarchyUnaryFieldsLengthMaterial front
  let mid:=texHierarchyPrimitiveRunMaterial step frontPaid c
  obtain ⟨frontChart,lastChart⟩:=(texHierarchyUnaryFieldsChartAppendMaterial (fun z=>c.tape (tableHead,z)) (c.heads tableHead) front [last]).mp chart
  have room : c.state.val+front.length≤5:=by rw [mode,four];decide
  obtain ⟨mode4,head,_parked,echo⟩:=texHierarchyPhysicalPayloadSkipFieldsMaterial tableHead front c room frontChart
  have modeExact : mid.state.val=4:=by
    have prior : mid.state.val=c.state.val+front.length:=mode4
    rw [prior,mode,four]
    rfl
  have live : mid.state.val<5:=by rw [modeExact];decide
  have headExact : mid.heads tableHead=c.heads tableHead+Int.ofNat frontPaid:=head
  change (∀ i<last,c.tape (tableHead,c.heads tableHead+Int.ofNat frontPaid+Int.ofNat i)=some true) ∧
    c.tape (tableHead,c.heads tableHead+Int.ofNat frontPaid+Int.ofNat last)=some false ∧ True at lastChart
  have marked : ∀ i<last,mid.tape (tableHead,mid.heads tableHead+Int.ofNat i)=some true:=by
    intro i hi
    rw [echo,headExact]
    exact lastChart.1 i hi
  have finalLive:=(texHierarchyPhysicalPayloadSkipMarksMaterial tableHead last mid live marked).1
  have length : texHierarchyUnaryFieldsLengthMaterial (front++[last])=frontPaid+last+1:=by
    rw [texHierarchyUnaryFieldsLengthAppendMaterial]
    change frontPaid+(last+1+0)=_
    omega
  let prefixPaid:=frontPaid+last
  have prior : (texHierarchyPrimitiveRunMaterial step prefixPaid c).state.val=4:=by
    unfold prefixPaid
    rw [texHierarchyPrimitiveRunAppendMaterial]
    change (texHierarchyPrimitiveRunMaterial step last mid).state.val=4
    have same : (texHierarchyPrimitiveRunMaterial step last mid).state=mid.state:=finalLive
    rw [same,modeExact]
  have before : t≤prefixPaid:=by dsimp [prefixPaid];omega
  let rest:=prefixPaid-t
  have sum : prefixPaid=t+rest:=by dsimp [rest];omega
  let reached:=texHierarchyPrimitiveRunMaterial step t c
  have absorbed:=texHierarchyPhysicalPayloadSkipDoneAbsorbsMaterial tableHead reached impossible rest
  have replay : texHierarchyPrimitiveRunMaterial step prefixPaid c=texHierarchyPrimitiveRunMaterial step rest reached:=by
    rw [sum,texHierarchyPrimitiveRunAppendMaterial]
  have terminal : (texHierarchyPrimitiveRunMaterial step prefixPaid c).state=5:=
    (congrArg (fun x=>x.state) replay).trans absorbed
  rw [terminal] at prior
  exact (by decide : (5:Fin 7).val≠4) prior

end TwoTapes.Physical.Preparation
