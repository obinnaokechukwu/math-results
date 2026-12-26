module
public import WindowTexActualFirstDirectHeaderAndArmPrefixBExteriorMaterial
public import WindowTexActualLateDirectChildAuthorPrefixBExteriorMaterial
public import WindowTexActualLateDirectBExteriorPhaseSpliceMaterial
public import WindowTexActualFirstDirectZeroMidMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualFirstDirectZeroPreparedMaterialPrefixBExterior {p h b r : Nat}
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
    (ownsA ownsB permitCode writeRecord writeHeader : Int → Prop)
    (aLease : ∀ i≤4,ownsA (c.headA+Int.ofNat i))
    (bLease : ∀ i≤4,ownsB (Bc+Int.ofNat i) ∧ writeRecord (Bc+Int.ofNat i))
    (rightLease : ∀ z,D≤z → z≤Bc-1 → ownsB z)
    (_code : permitCode (Bc-1)) (zeroGrant : writeHeader Bc) :
    let gr:=texEpochRecordGuidePos hg
    let T:=texOriginalFirstDirectReadOnlyEnterBc (a:=2*TexOriginalDirectDonorA p h) guide
    let pTime:=((Bc-1)-D).toNat+1+1
    let R:=run T (phaseSpliceOldCfg 2 c)
    let _y:=R pTime
    let prep:=texActualZeroSixBankMaterial (h:=h) hp hd hh hr hg slotLow
    let S:=phaseSpliceTable T prep (3:Fin 4) (phaseSpliceOldMode 2 (phaseSpliceOldMode 2 (0:Fin 2)))
    let _Q:=run S (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 c))
    let midTime:=pTime+11
    let midStop:=phaseSpliceNewMode 4 (phaseSpliceNewMode 4 (1:Fin 2))
    let op:=texOriginalFixedGuidePlaneOldTable gr (texParentFirstDirectAuthor (a:=2*TexOriginalDirectDonorA p h) hr)
    let V:=phaseSpliceTable S op midStop (0:Fin 3)
    let W:=run V (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 c)))
    let paid:=midTime+2
    let _done:=phaseSpliceNewMode 10 (2:Fin 3)
    let _z:=W paid
    ∀ t≤paid,∀ w,w<Bc-1 → (W t).tapeB w=c.tapeB w :=by
  intro gr T pTime R y prep S Q midTime midStop op V W paid done z
  have park:ownsA c.headA:=by
    have h:=aLease 0 (by decide)
    change ownsA (c.headA+0) at h
    rw [Int.add_zero] at h
    exact h
  have atChild:ownsB Bc:=by
    have h:=(bLease 0 (by decide)).1
    change ownsB (Bc+0) at h
    rw [Int.add_zero] at h
    exact h
  have near:=texOriginalFirstDirectActuallyEntersBc guide c entry D Bc atD span rightChart ownsA ownsB park rightLease atChild
  let c0:=phaseSpliceView (0:Fin 2) y
  have aY:=congrArg (fun d:Configuration 4 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)=>d.headA) near.2.1
  have a0:c0.headA=c.headA:=aY
  have bY:=congrArg (fun d:Configuration 4 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)=>d.headB) near.2.1
  have b0:c0.headB=Bc:=bY
  have aTapeY:=congrArg (fun d:Configuration 4 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)=>d.tapeA) near.2.1
  have tapeA:c0.tapeA=c.tapeA:=aTapeY
  have low0 (i:Nat)(hi:i≤4):slotLow (c0.tapeA (c.headA+Int.ofNat i))=decide (i=0):=by rw [tapeA]; exact lowChart i hi
  have end0 (i:Nat)(hi:i≤4):stationarySlotPayload (by decide:0<2) (c0.tapeA (c.headA+Int.ofNat i))=(if i=4 then (1:Fin 2) else 0):=by
    rw [tapeA]; exact endChart i hi
  have sixHeld:=texActualLateZeroSixPrefixBExteriorMaterial hp h0 hd hh hr hg c0 rfl c.headA Bc a0 b0 slotLow low0 end0
  have seedEq:phaseSpliceView (phaseSpliceOldMode 2 (phaseSpliceOldMode 2 (0:Fin 2))) y=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c0):=rfl
  have prepHeld:∀ t≤11,∀ w,w<Bc-1 → (run prep (phaseSpliceView (phaseSpliceOldMode 2 (phaseSpliceOldMode 2 (0:Fin 2))) y) t).tapeB w=
      (phaseSpliceView (phaseSpliceOldMode 2 (phaseSpliceOldMode 2 (0:Fin 2))) y).tapeB w:=by
    rw [seedEq]
    intro t ht w hw
    exact sixHeld t ht w (by omega)
  have armHeld:∀ t≤pTime,∀ w,w<Bc-1 → (R t).tapeB w=c.tapeB w:=fun t _ w _=>
    congrFun (texActualFirstDirectArmWholeBEchoMaterial guide (phaseSpliceOldCfg 2 c) t) w
  have midHeld:=texActualLateDirectBExteriorPhaseSpliceMaterial T prep (3:Fin 4) (phaseSpliceOldMode 2 (phaseSpliceOldMode 2 (0:Fin 2)))
    (phaseSpliceOldCfg 2 c) pTime 11 (Bc-1) (congrArg Configuration.state near.2.1) near.1 armHeld prepHeld
  obtain ⟨midFirst,midMode,midA,midB,_,_,_,_,_⟩:=
    texActualFirstDirectZeroMidMaterial hp h0 hd hh hr hg guide c entry D Bc atD span rightChart
      slotLow lowChart endChart ownsA ownsB writeRecord writeHeader aLease bLease rightLease zeroGrant
  let opSeed:=phaseSpliceView (0:Fin 3) (Q midTime)
  have opB:opSeed.headB=Bc:=midB
  have opOne:(run op opSeed 1).headB=Bc-1:=by
    change opSeed.headB-1=Bc-1
    rw [opB]
  have opHeld:=texActualLateDirectBExteriorBelowWritesMaterial op opSeed 2 (Bc-1) (by
    intro t ht
    have cases:t=0∨t=1:=by omega
    rcases cases with h|h
    · subst t
      exact Or.inl (by change Bc-1≤opSeed.headB; rw [opB]; omega)
    · subst t
      exact Or.inl (by rw [opOne]))
  exact texActualLateDirectBExteriorPhaseSpliceMaterial S op midStop (0:Fin 3) (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 c))
    midTime 2 (Bc-1) midMode midFirst midHeld opHeld

end TwoTapes.Physical.Preparation
