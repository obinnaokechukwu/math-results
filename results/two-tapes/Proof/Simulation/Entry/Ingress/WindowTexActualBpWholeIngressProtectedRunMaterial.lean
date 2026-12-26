module
public import WindowTexActualBpIngressProtectedFieldsMaterial
public import WindowTexActualBpReverseRawEchoMaterial
public import WindowTexRefinedActualReverseTwoSidedBpBank
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

private theorem texActualBpProtectedObserverSplice {n m a b : Nat} {X : Type}
    (F : Fin b→X) (T : Table n a b) (U : Table m a b) (gate : Fin n) (launch : Fin m)
    (left : ∀ q x y,F (T q x y).writeB=F y)
    (right : ∀ q x y,F (U q x y).writeB=F y) :
    ∀ q x y,F ((phaseSpliceTable T U gate launch q x y).writeB)=F y := by
  intro i x y
  unfold phaseSpliceTable
  split
  · dsimp only
    split
    · exact right launch x y
    · exact left ⟨i.val,by assumption⟩ x y
  · dsimp only
    exact right ⟨i.val-n,by have bound:=i.isLt; omega⟩ x y

/-- Each row of the actual concrete two-sided Bp author retains
the literal independent header, corrected shelf, B short ruler,
arithmetic bits, deepest old word, and logical stationary record
observation. Its reverse bank clears just Bp after the exact raw
echo at the scanned physical word. -/
theorem texActualBpWholeIngressProtectedRowMaterial {a b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (n : Nat) (longLo longHi shortLo shortHi : Fin a→Bool) :
    let obs:=texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hbody hret
    let T:=texRefinedActualReverseTwoSidedBpBank hg h0 hc hb hp hB hbody hret n longLo longHi shortLo shortHi
    ∀ q x y,obs (T q x y).writeB=obs y := by
  intro obs T
  let gr:=texEpochRecordGuidePos hg
  let corner:=texRefinedActualBpRightCornerTable (a:=a) hg h0 hc hb hp hB hbody hret
  let raw:=texRefinedActualReverseExpandedPlacement (b:=TexFixedArithFullB p b) n longLo longHi shortLo shortHi
  let guided:=texOriginalFixedGuidePlaneOldTable gr raw
  let reverse:=texRefinedActualBpClearGuidedRow hg h0 hc hb hp hB hbody hret guided
  let header:=texRefinedActualReverseBpHeaderTable (a:=a) hg h0 hc hb hp hB hbody hret
  have keepCorner : ∀ q x y,obs (corner q x y).writeB=obs y := by
    intro q x y
    unfold corner texRefinedActualBpRightCornerTable
    split
    · exact texActualBpIngressProtectedPutMaterial hg h0 hc hb hp hB hbody hret y 1
    · rfl
  have keepReverse : ∀ q x y,obs (reverse q x y).writeB=obs y := by
    intro q x y
    change obs (texRefinedActualFullBpPut hg h0 hc hb hp hB hbody hret (guided q x y).writeB 0)=obs y
    have rawEcho : (guided q x y).writeB=y :=
      texActualBpReverseGuidedRawEchoMaterial gr n longLo longHi shortLo shortHi q x y
    rw [rawEcho]
    exact texActualBpIngressProtectedPutMaterial hg h0 hc hb hp hB hbody hret y 0
  have keepHeader : ∀ q x y,obs (header q x y).writeB=obs y := by
    intro q x y
    unfold header texRefinedActualReverseBpHeaderTable
    dsimp only
    split
    · exact texActualBpIngressProtectedPutMaterial hg h0 hc hb hp hB hbody hret y 0
    · split
      · split
        · exact texActualBpIngressProtectedPutMaterial hg h0 hc hb hp hB hbody hret y 1
        · exact texActualBpIngressProtectedPutMaterial hg h0 hc hb hp hB hbody hret y 0
      · rfl
  unfold T texRefinedActualReverseTwoSidedBpBank
  exact texActualBpProtectedObserverSplice obs _ _ _ _
    (texActualBpProtectedObserverSplice obs _ _ _ _ keepCorner keepReverse) keepHeader

/-- On the literal same actual Bp author run, every physical paid
prefix and every B address retains the independent ingress
observation of its input. This transports the real prepared header,
short shelf and record chart without inferring any of them merely
from the reached guide or head position. -/
theorem texActualBpWholeIngressProtectedRunMaterial {a b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (n : Nat) (longLo longHi shortLo shortHi : Fin a→Bool)
    (c : Configuration ((2+(4*(n+2)+16))+3) a (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) :
    let obs:=texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hbody hret
    let T:=texRefinedActualReverseTwoSidedBpBank hg h0 hc hb hp hB hbody hret n longLo longHi shortLo shortHi
    ∀ t z,obs ((run T c t).tapeB z)=obs (c.tapeB z) := by
  intro obs T t
  have rows := texActualBpWholeIngressProtectedRowMaterial hg h0 hc hb hp hB hbody hret
    n longLo longHi shortLo shortHi
  induction t with
  | zero => intro z; rfl
  | succ t ih =>
    intro z
    let y:=run T c t
    let row:=T y.state (y.tapeA y.headA) (y.tapeB y.headB)
    change obs (overwrite y.tapeB y.headB row.writeB z)=obs (c.tapeB z)
    by_cases here:z=y.headB
    · rw [here,overwrite,ite_eq_left rfl]
      exact (rows y.state (y.tapeA y.headA) (y.tapeB y.headB)).trans (ih y.headB)
    · rw [overwrite,ite_eq_right here]
      exact ih z

end TwoTapes.Physical.Preparation
