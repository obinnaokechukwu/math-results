module
public import WindowTexActualLateZeroTenCausalSeamMaterial
public import WindowTexActualLateCodeThreeIngressPrefixBExteriorMaterial
public import WindowTexActualLateDirectChildAuthorPrefixBExteriorMaterial
public import WindowTexActualLateDirectBExteriorPhaseSpliceMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual zero10 branch preserves every paid raw B prefix
below the parent opcode cell. Real native code3 seek/author and
actual zero-six preparation share the reached Bc configuration. -/
theorem texActualLateZeroTenPrefixBExteriorMaterial {p h b r : Nat}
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
    let _y := R pTime
    let prep := texActualZeroSixBankMaterial (h:=h) hp hd hh hr hg slotLow
    let launch : Fin 6 := phaseSpliceOldMode 2 (phaseSpliceOldMode 2 (0:Fin 2))
    let S := phaseSpliceTable T prep edge launch
    let Q := run S (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 c))
    let paid := pTime+11
    ∀ t≤paid,∀ w,w<Bc-1 → (Q t).tapeB w=c.tapeB w := by
  intro gr seek advance T edge pTime R y prep launch S Q paid
  have park : ownsA c.headA := by
    have owned:=aLease 0 (by decide)
    change ownsA (c.headA+0) at owned
    rw [Int.add_zero] at owned
    exact owned
  have atBc : ownsB Bc := by
    have owned:=(bLease 0 (by decide)).1
    change ownsB (Bc+0) at owned
    rw [Int.add_zero] at owned
    exact owned
  obtain ⟨first,arrived,_visits,_codeTrue,_,_,_⟩:=
    texOriginalLateDirectFromStationaryActuallyAuthorsAndEntersBc hr gr guide c entry D Bc atD span
      rightChart ownsA ownsB permitCode park rightLease atBc code
  obtain ⟨_wholeFirst,_wholeHit,_wholeVisits,seam⟩:=
    texActualLateZeroTenCausalSeamMaterial hp h0 hd hh hr hg guide c entry D Bc atD span rightChart slotLow
      lowChart endChart ownsA ownsB permitCode writeRecord writeHeader aLease bLease rightLease code zeroGrant
  let c0:=phaseSpliceView (0:Fin 2) y
  have a0:c0.headA=c.headA:=seam.1
  have b0:c0.headB=Bc:=seam.2.1
  have A0:c0.tapeA=c.tapeA:=seam.2.2.1
  have low0 (i:Nat)(hi:i≤4):slotLow (c0.tapeA (c.headA+Int.ofNat i))=decide (i=0) := by
    rw [A0]
    exact lowChart i hi
  have end0 (i:Nat)(hi:i≤4):stationarySlotPayload (by decide : 0<2)
      (c0.tapeA (c.headA+Int.ofNat i))=(if i=4 then (1:Fin 2) else 0) := by
    rw [A0]
    exact endChart i hi
  have yState:y.state=edge:=congrArg Configuration.state arrived
  have launchSeed:phaseSpliceView launch y=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c0):=rfl
  have firstHeld:=texActualLateCodeThreeIngressPrefixBExteriorMaterial hr gr guide c entry D Bc atD span rightChart
    ownsA ownsB permitCode park rightLease atBc code
  have tailHeld:=texActualLateZeroSixPrefixBExteriorMaterial hp h0 hd hh hr hg c0 rfl c.headA Bc a0 b0 slotLow low0 end0
  have nextHeld : ∀ t≤11,∀ w,w<Bc-1 →
      (run prep (phaseSpliceView launch y) t).tapeB w=(phaseSpliceView launch y).tapeB w := by
    rw [launchSeed]
    intro t ht w below
    exact tailHeld t ht w (by omega)
  exact texActualLateDirectBExteriorPhaseSpliceMaterial T prep edge launch (phaseSpliceOldCfg 2 c)
    pTime 11 (Bc-1) yState first firstHeld nextHeld

end TwoTapes.Physical.Preparation
