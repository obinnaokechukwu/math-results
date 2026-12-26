module
public import WindowTexActualZeroAfterBcInputsMaterial
public import WindowTexActualPhaseFourSixSpliceMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual four-plus-six midpoint mode, exact configuration image and
visits. Both measured subbank runs are genuine native source owners. -/
theorem texActualFirstDirectZeroMidRunMaterial {p h b r : Nat}
    (hp : 0<p) (h0 : 0<h) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (hg : 0<r)
    (guide : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) → Bool)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (D Bc : Int) (atD : c.headB=D) (span : D≤Bc-1)
    (rightChart : ∀ z,D≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1))
    (slotLow : Fin (2*TexOriginalDirectDonorA p h) → Bool)
    (lowChart : ∀ i≤4,slotLow (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (endChart : ∀ i≤4,stationarySlotPayload (by decide : 0<2) (c.tapeA (c.headA+Int.ofNat i))=
      (if i=4 then (1:Fin 2) else 0))
    (ownsA ownsB writeRecord writeHeader : Int → Prop)
    (aLease : ∀ i≤4,ownsA (c.headA+Int.ofNat i))
    (bLease : ∀ i≤4,ownsB (Bc+Int.ofNat i) ∧ writeRecord (Bc+Int.ofNat i))
    (rightLease : ∀ z,D≤z → z≤Bc-1 → ownsB z)
    (zeroGrant : writeHeader Bc) :
    let T:=texOriginalFirstDirectReadOnlyEnterBc (a:=2*TexOriginalDirectDonorA p h) guide
    let pTime:=((Bc-1)-D).toNat+1+1
    let R:=run T (phaseSpliceOldCfg 2 c)
    let y:=R pTime
    let prep:=texActualZeroSixBankMaterial (h:=h) hp hd hh hr hg slotLow
    let S:=phaseSpliceTable T prep (3:Fin 4) (phaseSpliceOldMode 2 (phaseSpliceOldMode 2 (0:Fin 2)))
    let Q:=run S (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 c))
    let midTime:=pTime+11
    let midStop:=phaseSpliceNewMode 4 (phaseSpliceNewMode 4 (1:Fin 2))
    let c0:=phaseSpliceView (0:Fin 2) y
    let Z0:=run prep (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c0))
    (∀ t<midTime,(Q t).state≠midStop) ∧ (Q midTime).state=midStop ∧
    Q midTime=phaseSpliceNewCfg 4 (Z0 11) ∧
    ∀ t≤midTime,ownsA (Q t).headA ∧ ownsB (Q t).headB := by
  intro T pTime R y prep S Q midTime midStop c0 Z0
  let Z:=run prep (phaseSpliceView (0:Fin 6) y)
  have seedEq : phaseSpliceView (0:Fin 6) y=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c0) := rfl
  have replay (t : Nat) : Z t=Z0 t := congrArg (fun v=>run prep v t) seedEq
  obtain ⟨early,hit,visits0,nextFirst,nextHit,_,_,_,_,_,_,nextVisits⟩ :=
    texActualZeroAfterBcInputsMaterial hp h0 hd hh hr hg guide c entry D Bc atD span rightChart
      slotLow lowChart endChart ownsA ownsB writeRecord writeHeader aLease bLease rightLease zeroGrant
  have before (t : Nat) (cap : t<11) : (Z t).state≠5 := by
    rw [replay]
    exact nextFirst t cap
  have atStop : (Z 11).state=5 := by
    rw [replay]
    exact nextHit
  have owned (t : Nat) (cap : t≤11) : ownsA (Z t).headA ∧ ownsB (Z t).headB := by
    rw [replay]
    exact nextVisits t cap
  obtain ⟨midFirst,endQ,midMode,midVisits⟩ :=
    texActualPhaseFourSixSpliceMaterial T prep (phaseSpliceOldCfg 2 c) pTime
      hit early ownsA ownsB visits0 before atStop owned
  have final : Q midTime=phaseSpliceNewCfg 4 (Z0 11) :=
    endQ.trans (congrArg (phaseSpliceNewCfg 4) (replay 11))
  exact ⟨midFirst,midMode,final,midVisits⟩

end TwoTapes.Physical.Preparation
