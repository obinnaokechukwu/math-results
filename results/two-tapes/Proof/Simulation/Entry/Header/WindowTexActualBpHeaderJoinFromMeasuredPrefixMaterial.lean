module
public import WindowTexActualBpCornerReversePrefixMeasuredMaterial
public import WindowTexRefinedActualReverseBpHeader
public import WindowTexActualMeasuredPhaseAppendMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual reverse header bank consumes the genuinely measured
corner/clear prefix, preserving its exact physical landing, original
header words, guide chart and visit ledger. The prefix facts are
the literal outputs of texActualBpCornerReversePrefixMeasuredMaterial.
The original header first marker, not a supplied future state, drives
the final real return to h. -/
theorem texActualBpHeaderJoinFromMeasuredPrefixMaterial {a b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (n L m s : Nat) (mp : 0<m) (fit : m≤L) (positive : 0<s) (sFit : s≤L)
    (longLo longHi shortLo shortHi : Fin a → Bool)
    (c : Configuration 2 a (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (h Bc : Int)
    (layout : Bc=h+Int.ofNat s+Int.ofNat (4*L+1+(n+2)*m))
    (header : ∀ i<s,(texChildHeaderPackedWriter hbody).first
      (unitRulerOld hret (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (h+Int.ofNat i))))=decide (i=0))
    (ownsA ownsB writeGuide : Int → Prop)
    (leaseA : ∀ i<L,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ z,h≤z → z≤Bc-1 → ownsB z ∧ writeGuide z) :
    let q:=4*(n+2)+16
    let corner:=texRefinedActualBpRightCornerTable (a:=a) hg h0 hc hb hp hB hbody hret
    let raw:=texRefinedActualReverseExpandedPlacement (b:=TexFixedArithFullB p b) n longLo longHi shortLo shortHi
    let reverse:=texRefinedActualBpClearGuidedRow hg h0 hc hb hp hB hbody hret
      (texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) raw)
    let J:=phaseSpliceTable corner reverse (1:Fin 2) (⟨0,texActualBpPrefixWidthPos n⟩:Fin q)
    let jseed:=phaseSpliceOldCfg q c
    let d:=(n+2)*(m+m)+4*(L+L)
    let stop:=phaseSpliceNewMode 2 (⟨q-1,Nat.sub_lt (texActualBpPrefixWidthPos n) (by decide : 0<1)⟩:Fin q)
    let prefixRun:=run J jseed
    let prefixPaid:=1+d
    let prefixOut:=prefixRun prefixPaid
    let read:=texRefinedActualFullBpRead hg h0 hc hb hp hB hbody hret
    prefixOut.state=stop →
    (∀ t<prefixPaid,(prefixRun t).state≠stop) →
    prefixOut.headA=c.headA → prefixOut.headB=h+Int.ofNat s →
    prefixOut.tapeA=c.tapeA →
    (∀ z,h+Int.ofNat s<z → z≤Bc-1 → read (prefixOut.tapeB z)=(if z=Bc-1 then 1 else 0)) →
    (∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) (prefixOut.tapeB z)=
      stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z)) →
    (∀ z,z<h+Int.ofNat s ∨ Bc-1<z → prefixOut.tapeB z=c.tapeB z) →
    (∀ t≤prefixPaid,ownsA (prefixRun t).headA ∧ ownsB (prefixRun t).headB) →
    let H:=texRefinedActualReverseBpHeaderTable (a:=a) hg h0 hc hb hp hB hbody hret
    let T:=phaseSpliceTable J H stop (0:Fin 3)
    let R:=run T (phaseSpliceOldCfg 3 jseed)
    let paid:=prefixPaid+(s+1)
    let out:=R paid
    paid≤(2*(n+2)+11)*L ∧
    out.state=phaseSpliceNewMode (2+q) (2:Fin 3) ∧
    (∀ t<paid,(R t).state≠phaseSpliceNewMode (2+q) (2:Fin 3)) ∧
    out.headA=c.headA ∧ out.headB=h ∧ out.tapeA=c.tapeA ∧
    (∀ z,h≤z → z≤Bc-1 → read (out.tapeB z)=(if z=h ∨ z=Bc-1 then 1 else 0)) ∧
    (∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) (out.tapeB z)=
      stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ z,z<h ∨ Bc-1<z → out.tapeB z=c.tapeB z) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro q corner raw reverse J jseed d stop prefixRun prefixPaid prefixOut read
    prefixDone prefixEarly prefixA prefixB prefixTapeA prefixTag prefixOuter prefixExterior prefixVisits H T R paid out
  let headerInput:=phaseSpliceView (0:Fin 3) prefixOut
  have prod : 1≤(n+2)*m := Nat.succ_le_of_lt (Nat.mul_pos (by omega) mp)
  have offNat : 2≤4*L+1+(n+2)*m := by omega
  have offInt : (2:Int)≤((4*L+1+(n+2)*m:Nat):Int) := Int.ofNat_le.mpr offNat
  have layoutI : Bc=h+(s:Int)+((4*L+1+(n+2)*m:Nat):Int) := layout
  have sNonneg : 0≤(s:Int) := Int.natCast_nonneg s
  have far : h+(s:Int)<Bc-1 := by omega
  have hdrChart (i : Nat) (hi : i<s) :
      (texChildHeaderPackedWriter hbody).first (unitRulerOld hret
        (stationarySlotOld (texEpochRecordGuidePos hg) (headerInput.tapeB (h+Int.ofNat i))))=decide (i=0) := by
    change (texChildHeaderPackedWriter hbody).first (unitRulerOld hret
      (stationarySlotOld (texEpochRecordGuidePos hg) (prefixOut.tapeB (h+Int.ofNat i))))=_
    have iLt : (i:Int)<(s:Int) := Int.ofNat_lt.mpr hi
    have before : h+Int.ofNat i<h+Int.ofNat s := by
      change h+(i:Int)<h+(s:Int)
      omega
    rw [prefixExterior _ (Or.inl before)]
    exact header i hi
  have Lpos : 0<L := by omega
  have park : ownsA headerInput.headA := by
    change ownsA prefixOut.headA
    rw [prefixA]
    simpa using leaseA 0 Lpos
  have headerLease (i : Nat) (hi : i≤s) :
      ownsB (h+Int.ofNat i) ∧ writeGuide (h+Int.ofNat i) := by
    have iLe : (i:Int)≤(s:Int) := Int.ofNat_le.mpr hi
    have iNonneg : 0≤(i:Int) := Int.natCast_nonneg i
    apply leaseB
    · change h≤h+(i:Int)
      omega
    · change h+(i:Int)≤Bc-1
      omega
  obtain ⟨hdrDone,hdrEarly,hdrAtA,hdrAtB,hdrTapeA,hdrTag,hdrOwned,_,hdrOuter,hdrOutside⟩ :=
    texRefinedActualReverseBpHeaderMeasured hg h0 hc hb hp hB hbody hret headerInput h s positive rfl prefixB
      ownsA ownsB writeGuide hdrChart park headerLease
  let last:=run H headerInput (s+1)
  obtain ⟨first,finished,mode,visits⟩:=texActualMeasuredPhaseAppendMaterial J H jseed
    prefixPaid (s+1) (Nat.succ_pos _) stop (0:Fin 3) (2:Fin 3)
    prefixDone prefixEarly ownsA ownsB prefixVisits hdrEarly hdrDone hdrOwned
  have final : out=phaseSpliceNewCfg (2+q) last := finished
  have cost : paid≤(2*(n+2)+11)*L := by
    dsimp [paid,prefixPaid,d]
    have shortBill : (n+2)*(m+m)≤(n+2)*L+(n+2)*L :=
      (Nat.mul_le_mul_left (n+2) (Nat.add_le_add fit fit)).trans_eq (Nat.mul_add _ _ _)
    have budget : (2*(n+2)+11)*L=((n+2)*L+(n+2)*L)+11*L := by
      rw [Nat.add_mul,Nat.mul_assoc]
      omega
    rw [budget]
    omega
  refine ⟨cost,mode,first,?_,?_,?_,?_,?_,?_,visits⟩
  · rw [final]
    exact hdrAtA.trans prefixA
  · rw [final]
    exact hdrAtB
  · rw [final]
    exact hdrTapeA.trans prefixTapeA
  · intro z low high
    rw [final]
    change read (last.tapeB z)=(if z=h ∨ z=Bc-1 then 1 else 0)
    by_cases hz : z≤h+Int.ofNat s
    · let i := (z-h).toNat
      have cast : (i:Int)=z-h := Int.toNat_of_nonneg (by omega)
      have hzI : z≤h+(s:Int) := hz
      have bound : i≤s := Int.ofNat_le.mp (by omega)
      have eq : h+Int.ofNat i=z := by
        change h+(i:Int)=z
        omega
      have tag:=hdrTag i bound
      rw [eq] at tag
      have iff : i=0 ↔ z=h ∨ z=Bc-1 := by omega
      simpa only [iff] using tag
    · have late : h+Int.ofNat s<z := Int.lt_of_not_ge hz
      have lateI : h+(s:Int)<z := late
      have outside := hdrOutside z (Or.inr late)
      rw [outside]
      change read (prefixOut.tapeB z)=_
      have notHome : z≠h := by omega
      exact (prefixTag z late high).trans (by simp [notHome])
  · intro z
    rw [final]
    exact (hdrOuter (s+1) z).trans (prefixOuter z)
  · intro z off
    rw [final]
    change last.tapeB z=c.tapeB z
    rw [hdrOutside z (by
      rcases off with l|r
      · exact Or.inl l
      · apply Or.inr
        change h+(s:Int)<z
        omega)]
    exact prefixExterior z (by
      rcases off with l|r
      · apply Or.inl
        change z<h+(s:Int)
        omega
      · exact Or.inr r)

end TwoTapes.Physical.Preparation
