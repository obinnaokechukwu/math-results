module
public import WindowTexActualLateDirectIngressCodeThreeMaterial
public import WindowTexActualZeroSixNamedMeasuredMaterial
public import WindowTexActualMeasuredPhaseAppendMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- A real late sibling zero branch: original code3 ingress (4 modes)
and the current actual measured zero-six table. The source child record
and independent left/end fields are authored by the physical paid copy.
This is a distinct actual table, not an assumed equality to the old
unavailable coupled-rewind owner. -/
theorem texActualLateZeroTenCausalSeamMaterial {p h b r : Nat}
    (hp : 0<p) (h0 : 0<h) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (hg : 0<r)
    (guide : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (D Bc : Int) (atD : c.headB=D) (span : D≤Bc-1)
    (rightChart : ∀ z,D≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1))
    (slotLow : Fin (2*TexOriginalDirectDonorA p h)→Bool)
    (lowChart : ∀ i≤4,slotLow (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (endChart : ∀ i≤4,stationarySlotPayload (by decide : 0<2) (c.tapeA (c.headA+Int.ofNat i))=
      (if i=4 then (1:Fin 2) else 0))
    (ownsA ownsB permitCode writeRecord writeHeader : Int→Prop)
    (aLease : ∀ i≤4,ownsA (c.headA+Int.ofNat i))
    (bLease : ∀ i≤4,ownsB (Bc+Int.ofNat i) ∧ writeRecord (Bc+Int.ofNat i))
    (rightLease : ∀ z,D≤z → z≤Bc-1 → ownsB z)
    (code : permitCode (Bc-1)) (zeroGrant : writeHeader Bc) :
    let gr := texEpochRecordGuidePos hg
    let seek := texOriginalRetainedSeekParentRight guide
    let advance := texOriginalLateDirectIngressAuthor hr gr
    let T := phaseSpliceTable seek advance (1:Fin 2) (0:Fin 2)
    let edge := phaseSpliceNewMode 2 (1:Fin 2)
    let pTime := ((Bc-1)-D).toNat+1+1
    let R := run T (phaseSpliceOldCfg 2 c)
    let y := R pTime
    let prep := texActualZeroSixBankMaterial (h:=h) hp hd hh hr hg slotLow
    let launch : Fin 6 := phaseSpliceOldMode 2 (phaseSpliceOldMode 2 (0:Fin 2))
    let S := phaseSpliceTable T prep edge launch
    let Q := run S (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 c))
    let paid := pTime+11
    let stop : Fin 6 := phaseSpliceNewMode 4 (1:Fin 2)
    let done := phaseSpliceNewMode 4 stop
    let z := Q paid
    (∀ t<paid,(Q t).state≠done) ∧ z.state=done ∧
    (∀ t≤paid,ownsA (Q t).headA ∧ ownsB (Q t).headB) ∧
    (let c0:=phaseSpliceView (0:Fin 2) y
     let V:=run prep (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c0))
     c0.headA=c.headA ∧ c0.headB=Bc ∧ c0.tapeA=c.tapeA ∧
     c0.tapeB=overwrite c.tapeB (Bc-1) (texLaneGuidePackedLateDirectCode hr gr (c.tapeB (Bc-1))) ∧
     unitRulerBits (stationarySlotOld gr (c0.tapeB (Bc-1)))=texLateDirectReturnCode ∧
     z=phaseSpliceNewCfg 4 (V 11)) := by
  intro gr seek advance T edge pTime R y prep launch S Q paid stop done z
  have park : ownsA c.headA := by
    have h := aLease 0 (by decide)
    change ownsA (c.headA+0) at h
    rw [Int.add_zero] at h
    exact h
  have atBc : ownsB Bc := by
    have h := (bLease 0 (by decide)).1
    change ownsB (Bc+0) at h
    rw [Int.add_zero] at h
    exact h
  obtain ⟨first,arrived,visits,codeTrue,_,_,_⟩ :=
    texOriginalLateDirectFromStationaryActuallyAuthorsAndEntersBc hr gr guide c entry D Bc atD span
      rightChart ownsA ownsB permitCode park rightLease atBc code
  let c0 := phaseSpliceView (0:Fin 2) y
  have yA : y.headA=c.headA := congrArg Configuration.headA arrived
  have yB : y.headB=Bc := congrArg Configuration.headB arrived
  have yTapeA : y.tapeA=c.tapeA := congrArg Configuration.tapeA arrived
  have yTapeB : y.tapeB=overwrite c.tapeB (Bc-1) (texLaneGuidePackedLateDirectCode hr gr (c.tapeB (Bc-1))) :=
    congrArg Configuration.tapeB arrived
  have a0 : c0.headA=c.headA := yA
  have b0 : c0.headB=Bc := yB
  have A0 : c0.tapeA=c.tapeA := yTapeA
  have B0 : c0.tapeB=overwrite c.tapeB (Bc-1) (texLaneGuidePackedLateDirectCode hr gr (c.tapeB (Bc-1))) := yTapeB
  have low0 (i : Nat) (hi : i≤4) : slotLow (c0.tapeA (c.headA+Int.ofNat i))=decide (i=0) := by
    rw [A0]; exact lowChart i hi
  have end0 (i : Nat) (hi : i≤4) : stationarySlotPayload (by decide : 0<2)
      (c0.tapeA (c.headA+Int.ofNat i))=(if i=4 then (1:Fin 2) else 0) := by
    rw [A0]; exact endChart i hi
  let seed := phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c0)
  let V := run prep seed
  obtain ⟨preFirst,preState,_,_,_,_,_,_,visited,_⟩ :=
    texActualZeroSixNamedMeasuredMaterial hp h0 hd hh hr hg c0 rfl c.headA Bc a0 b0
      slotLow low0 end0 ownsA ownsB writeRecord writeHeader aLease bLease zeroGrant
  have yState : y.state=edge := congrArg Configuration.state arrived
  have launchSeed : phaseSpliceView launch y=seed := by
    rfl
  obtain ⟨early,finish,hit,allVisits⟩ :=
    texActualMeasuredPhaseAppendMaterial T prep (phaseSpliceOldCfg 2 c) pTime 11 (by decide)
      edge launch stop yState first ownsA ownsB visits
      (by rw [launchSeed]; exact preFirst)
      (by rw [launchSeed]; exact preState)
      (by rw [launchSeed]; exact visited)
  have final : z=phaseSpliceNewCfg 4 (V 11) := by
    change Q (pTime+11)=_
    exact finish.trans (congrArg (fun x=>phaseSpliceNewCfg 4 (run prep x 11)) launchSeed)
  exact ⟨early,hit,allVisits,a0,b0,A0,B0,codeTrue,final⟩

end TwoTapes.Physical.Preparation
