module
public import WindowTexRefinedActualBpRightCorner
public import WindowTexRefinedActualReverseExpandedBpClearMeasured
public import WindowTexRefinedActualReverseBpHeader
public import WindowTexActualBpHeaderJoinFromMeasuredPrefixMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One fixed physical candidate guide-author bank after actually
reached Bc−1: paid corner stamp, actual reverse expanded corridor,
actual protected header read. The compiled range depends only on n,
never s or m. All already authored outer guide words are echoed.
No recursive descent or global mount is asserted here. -/
def texRefinedActualReverseTwoSidedBpBank {a b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (n : Nat) (longLo longHi shortLo shortHi : Fin a→Bool) :
    Table ((2+(4*(n+2)+16))+3) a (TexEpochRecordGuideSize g*TexFixedArithFullB p b) :=
  let corner := texRefinedActualBpRightCornerTable (a:=a) hg h0 hc hb hp hB hbody hret
  let raw := texRefinedActualReverseExpandedPlacement (b:=TexFixedArithFullB p b) n longLo longHi shortLo shortHi
  let reverse := texRefinedActualBpClearGuidedRow hg h0 hc hb hp hB hbody hret
    (texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) raw)
  let first := phaseSpliceTable corner reverse (1 : Fin 2) ⟨0,by omega⟩
  let stop := phaseSpliceNewMode 2 (⟨4*(n+2)+16-1,by omega⟩ : Fin (4*(n+2)+16))
  phaseSpliceTable first (texRefinedActualReverseBpHeaderTable hg h0 hc hb hp hB hbody hret)
    stop (0 : Fin 3)

/-- Actual candidate two-sided guide restoration from the real
right corner and A-home. Every address in the revised B corridor
is physically paid, and the original input header's first flag
selects h. No raw guide chart is a premise; no fictitious visit.
The result retains the complete existing outer guide tuple. -/
theorem texRefinedActualReverseTwoSidedBpMeasured {a b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (n L m s : Nat) (mp : 0<m) (fit : m≤L) (positive : 0<s) (sFit : s≤L)
    (longLo longHi shortLo shortHi : Fin a → Bool)
    (c : Configuration 2 a (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (entry : c.state=0) (h Bc : Int)
    (layout : Bc=h+Int.ofNat s+Int.ofNat (4*L+1+(n+2)*m))
    (atCorner : c.headB=Bc-1)
    (long : ∀ i<L,let w:=c.tapeA (c.headA+Int.ofNat i)
      longLo w=decide (i=0) ∧ longHi w=decide (i+1=L))
    (short : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      shortLo w=decide (i=0) ∧ shortHi w=decide (i+1=m))
    (header : ∀ i<s,(texChildHeaderPackedWriter hbody).first
      (unitRulerOld hret (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (h+Int.ofNat i))))=decide (i=0))
    (ownsA ownsB writeGuide : Int → Prop)
    (leaseA : ∀ i<L,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ z,h≤z → z≤Bc-1 → ownsB z ∧ writeGuide z) :
    let T := texRefinedActualReverseTwoSidedBpBank (a:=a) hg h0 hc hb hp hB hbody hret n longLo longHi shortLo shortHi
    let seed := phaseSpliceOldCfg 3 (phaseSpliceOldCfg (4*(n+2)+16) c)
    let R := run T seed
    let paid := 1+((n+2)*(m+m)+4*(L+L))+(s+1)
    let out := R paid
    let read := texRefinedActualFullBpRead hg h0 hc hb hp hB hbody hret
    paid≤(2*(n+2)+11)*L ∧
    out.state=phaseSpliceNewMode (2+(4*(n+2)+16)) (2:Fin 3) ∧
    (∀ t<paid,(R t).state≠phaseSpliceNewMode (2+(4*(n+2)+16)) (2:Fin 3)) ∧
    out.headA=c.headA ∧ out.headB=h ∧ out.tapeA=c.tapeA ∧
    (∀ z,h≤z → z≤Bc-1 → read (out.tapeB z)=(if z=h ∨ z=Bc-1 then 1 else 0)) ∧
    (∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) (out.tapeB z)=
      stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ z,z<h ∨ Bc-1<z → out.tapeB z=c.tapeB z) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro T seed R paid out read
  obtain ⟨prefixDone,prefixEarly,prefixA,prefixB,prefixTapeA,prefixTag,prefixOuter,prefixExterior,prefixVisits⟩ :=
    texActualBpCornerReversePrefixMeasuredMaterial hg h0 hc hb hp hB hbody hret n L m s mp fit
      longLo longHi shortLo shortHi c entry h Bc layout atCorner long short ownsA ownsB writeGuide leaseA leaseB
  exact texActualBpHeaderJoinFromMeasuredPrefixMaterial hg h0 hc hb hp hB hbody hret n L m s mp fit positive sFit
    longLo longHi shortLo shortHi c h Bc layout header ownsA ownsB writeGuide leaseA leaseB
    prefixDone prefixEarly prefixA prefixB prefixTapeA prefixTag prefixOuter prefixExterior prefixVisits

end TwoTapes.Physical.Preparation
