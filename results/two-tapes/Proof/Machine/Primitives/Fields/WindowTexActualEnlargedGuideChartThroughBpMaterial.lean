module
public import WindowTexActualBpIngressProtectedFieldsMaterial
public import WindowTexActualEnlargedPlacementAndDepositGuideCorridorMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual enlarged allocator-authored W placement and short
deposit fields on its exact attained tape, transported through
the actual whole-B echo at home/corner and genuine Bp protected
tuple. The independent outer payload, not merely the conjunction
mirror marker, is preserved. Physical blocks give the actual
strict high-before-deposit geometry. -/
theorem texActualEnlargedGuideChartThroughBpMaterial {b p h k : Nat}
    (D : (Fin (k+1)→Bool)≃Fin h) (hg : 0<h)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (start before reached : Int→Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (W : Int) (blocks m : Nat) (mp : 0<m) (room : 10≤blocks) :
    let B0:=W+Int.ofNat ((blocks+1)*m-1)
    let Bc:=W+Int.ofNat ((blocks+2)*m)
    before=start →
    (∀ z,texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (reached z)=
      texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (before z)) →
    (∀ z,W≤z → z<B0 →
      texEpochRecordLeftRead hg (start z)=decide (z=W) ∧
      (∀ l,texEpochLaneGuideRead D hg (start z) l=decide (l=Fin.last k ∧ z=W+Int.ofNat (6*m))) ∧
      texEpochMirrorHighMarker D hg (start z)=false) →
    (∀ i<m,let z:=B0+Int.ofNat i
      texEpochRecordLeftRead hg (start z)=decide (i+1=m) ∧
      (∀ l,texEpochLaneGuideRead D hg (start z) l=(decide (l=Fin.last k)&&decide (i+1=m))) ∧
      texEpochMirrorHighMarker D hg (start z)=decide (i+1=m)) →
    (∀ z,W≤z → z<Bc-2 →
      texEpochRecordLeftRead hg (reached z)=decide (z=W) ∧
      (∀ l,texEpochLaneGuideRead D hg (reached z) l=decide (l=Fin.last k ∧ z=W+Int.ofNat (6*m))) ∧
      texEpochMirrorHighMarker D hg (reached z)=false) ∧
    (texEpochRecordLeftRead hg (reached (Bc-2))=true ∧
      (∀ l,texEpochLaneGuideRead D hg (reached (Bc-2)) l=decide (l=Fin.last k)) ∧
      texEpochMirrorHighMarker D hg (reached (Bc-2))=true) :=by
  intro B0 Bc beforeEq held localW deposit
  have lower : 8*m≤(blocks+1)*m :=Nat.mul_le_mul_right m (by omega)
  have highRoom : W+Int.ofNat (6*m)<B0 :=by
    apply Int.add_lt_add_left
    exact Int.ofNat_lt.mpr (by omega)
  have span : 1≤(blocks+1)*m :=by omega
  have expanded : (blocks+2)*m=(blocks+1)*m+m :=by
    change ((blocks+1)+1)*m=(blocks+1)*m+m
    rw [Nat.add_mul,Nat.one_mul]
  have edge : B0+Int.ofNat (m-1)=Bc-2 :=by
    change W+Int.ofNat ((blocks+1)*m-1)+Int.ofNat (m-1)=W+Int.ofNat ((blocks+2)*m)-2
    rw [expanded]
    simp only [Int.ofNat_eq_natCast,Int.natCast_sub span,Int.natCast_sub (show 1≤m by omega),Int.natCast_add]
    omega
  have localChart:=texActualEnlargedPlacementAndDepositGuideCorridorMaterial D hg start W B0 (Bc-2) m mp highRoom edge localW deposit
  let gr:=texEpochRecordGuidePos hg
  have payload (z : Int) : stationarySlotPayload gr (reached z)=stationarySlotPayload gr (start z) :=by
    have eq:=congrArg Prod.fst (held z)
    change stationarySlotPayload gr (reached z)=stationarySlotPayload gr (before z) at eq
    rw [beforeEq] at eq
    exact eq
  have left (z : Int) : texEpochRecordLeftRead hg (reached z)=texEpochRecordLeftRead hg (start z) :=by
    unfold texEpochRecordLeftRead
    exact congrArg (fun w=>decide (stationarySlotPayload (by decide : 0<2) w=(1:Fin 2))) (payload z)
  have lane (z : Int) (l : Fin (k+1)) : texEpochLaneGuideRead D hg (reached z) l=texEpochLaneGuideRead D hg (start z) l :=by
    unfold texEpochLaneGuideRead texEpochRecordGuideRead
    exact congrArg (fun w=>D.symm (stationarySlotOld (by decide : 0<2) w) l) (payload z)
  have marker (z : Int) : texEpochMirrorHighMarker D hg (reached z)=texEpochMirrorHighMarker D hg (start z) :=by
    unfold texEpochMirrorHighMarker
    rw [left z,lane z (Fin.last k)]
  refine ⟨?_,?_⟩
  · intro z lo hi
    have f:=localChart.1 z lo hi
    exact ⟨(left z).trans f.1,fun l=>(lane z l).trans (f.2.1 l),(marker z).trans f.2.2⟩
  · exact ⟨(left (Bc-2)).trans localChart.2.1,fun l=>(lane (Bc-2) l).trans (localChart.2.2.1 l),
      (marker (Bc-2)).trans localChart.2.2.2⟩

end TwoTapes.Physical.Preparation
