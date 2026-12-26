module
public import WindowTexActualFirstIngressMeasuredOutcomeMaterial
public import WindowTexActualFirstIngressChildRecordColumnsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Read the actual child I1 columns from the same literal measured
first-direct stage and complete branch. Actual parent columns and
the physical staged A/deposit data equations discharge the native
column proof, without assuming a logical child record or a future run. -/
theorem texActualFirstIngressOutcomeChildColumnsMaterial {p a b k h g : Nat}
    (hp : 0<p) (ha : 0<a) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (E : Fin p≃(Fin k→Fin g×Bool)) (logical : TexActualVirtualRecordMaterial k g)
    (C : TexActualR6FirstDirectFixedBanksMaterial k (2*TexOriginalDirectDonorA p a)
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (seed : Configuration (texActualR6FirstDirectStageModeCountMaterial k)
      (2*TexOriginalDirectDonorA p a) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (stagePaid localPaid L m s e : Nat) (Bp Bc Aj : Int) (center : Fin k→Nat)
    (parent : Int→Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (ownsA ownsB : Int→Prop)
    (left : ∀ j,2*m≤center j) (right : ∀ j,center j+2*m≤4*L)
    (parentColumns : ∀ i<4*L+1,∀ j : Fin k,
      texActualSelectedRecordColumnMaterial hp hd hr hg E (parent (Bp+Int.ofNat s+Int.ofNat i)) j=
      (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*L)),decide (i=2*L)))
    (marked : ∀ j i,i≤4*L →
      (texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (parent ((Bp+Int.ofNat s)+Int.ofNat i))) j).2=decide (i=center j))
    (outcome : TexActualFirstIngressMeasuredOutcomeMaterial hp ha hd hr hg C seed stagePaid localPaid e m Bc ownsA ownsB) :
    let y:=run C.stage seed stagePaid
    let R:=run (texActualR6FirstDirectFixedIngressTableMaterial C)
      (phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 seed)))
    let out:=R (stagePaid+1+localPaid)
    y.headA=Aj →
    (∀ j i,i<4*m+1 → E (stationaryTaggedSlotData hp (texOriginalDirectEndpointOld
      (texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet a) hp (y.tapeA (Aj+Int.ofNat i))))) j=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (parent ((Bp+Int.ofNat s)+Int.ofNat (center j-2*m+i)))) j) →
    ∀ i<4*m+1,∀ j : Fin k,
      texActualSelectedRecordColumnMaterial hp hd hr hg E (out.tapeB (Bc+Int.ofNat e+Int.ofNat i)) j=
        (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*m)),decide (i=2*m)) := by
  intro y R out atA staged
  unfold TexActualFirstIngressMeasuredOutcomeMaterial at outcome
  dsimp only at outcome
  obtain ⟨_,_,_,_,_,_,dataOut,_,_,_,_⟩:=outcome
  let donorData:=fun i:Nat=>texActualGuidedDepositDataMaterial hp (y.tapeA (Aj+Int.ofNat i))
  have deposited (i : Nat) (hi : i≤4*m) :
      stationaryTaggedSlotData hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
          (stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB ((Bc+Int.ofNat e)+Int.ofNat i))))))=donorData i := by
    have q:=dataOut i hi
    change stationaryTaggedSlotData hp (texHeaderBody hd
      (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB ((Bc+Int.ofNat e)+Int.ofNat i)))))=
      texActualGuidedDepositDataMaterial hp (y.tapeA (y.headA+Int.ofNat i)) at q
    rw [atA] at q
    exact q
  exact (texActualFirstIngressChildRecordColumnsMaterial hp hd hh hr hg E logical L m s e Bp Bc
    center parent out.tapeB donorData left right parentColumns marked staged deposited).2

end TwoTapes.Physical.Preparation
