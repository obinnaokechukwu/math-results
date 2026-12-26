module
public import WindowTexRefinedActualBpClearGuidedRowMaterial
public import WindowTexOriginalFixedGuidePlaneOldRun
public import WindowTexRefinedActualBpRightCorner
public import WindowTexRefinedActualReverseBpHeader
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega
public import WindowTexActualBpReverseExpandedAEchoMaterial
public import WindowTexRefinedActualReverseTwoSidedBpBank

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Native old-guide projection on an abstract raw table: no large
concrete selected bank is unfolded to establish this one field. -/
theorem texActualBpGuideOldWriteAFieldMaterial {q a b r : Nat}
    (hr : 0<r) (T : Table q a b) (i : Fin q) (x : Fin a) (y : Fin (r*b)) :
    (texOriginalFixedGuidePlaneOldTable hr T i x y).writeA=
      (T i x (stationarySlotOld hr y)).writeA :=rfl

/-- Native Bp clear wrapper changes the actual B word, not its A
write. The input is a typed abstract table, avoiding reduction of
a particular selected reverse construction. -/
theorem texActualBpClearGuidedWriteAFieldMaterial {q a b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (T : Table q a (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (i : Fin q) (x : Fin a) (y : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) :
    (texRefinedActualBpClearGuidedRow hg h0 hc hb hp hB hbody hret T i x y).writeA=(T i x y).writeA :=rfl

/-- Every actual local corner and actual header instruction echoes
the physical scanned A word, including the terminal rows. -/
theorem texActualBpCornerWriteAEchoMaterial {a b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (i : Fin 2) (x : Fin a) (y : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) :
    (texRefinedActualBpRightCornerTable hg h0 hc hb hp hB hbody hret i x y).writeA=x := by
  unfold texRefinedActualBpRightCornerTable
  split <;> rfl

theorem texActualBpHeaderWriteAEchoMaterial {a b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (i : Fin 3) (x : Fin a) (y : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) :
    (texRefinedActualReverseBpHeaderTable hg h0 hc hb hp hB hbody hret i x y).writeA=x := by
  unfold texRefinedActualReverseBpHeaderTable
  dsimp only
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

/-- Exact signed phase splice field, including the paid handoff row. -/
theorem texActualBpPhaseSpliceWriteAEchoMaterial {n m a b : Nat}
    (T : Table n a b) (U : Table m a b) (gate : Fin n) (launch : Fin m)
    (left : ∀ i x y,(T i x y).writeA=x) (right : ∀ i x y,(U i x y).writeA=x) :
    ∀ i x y,(phaseSpliceTable T U gate launch i x y).writeA=x := by
  intro i x y
  unfold phaseSpliceTable
  split
  · dsimp only
    split
    · exact right launch x y
    · exact left ⟨i.val,by assumption⟩ x y
  · dsimp only
    exact right ⟨i.val-n,by have bound:=i.isLt; omega⟩ x y

/-- A true per-row A-echo law implies exact whole A custody at
every prefix, with the actual paid head moves retained. -/
theorem texActualBpWriteAEchoEveryRunPrefixMaterial {q a b : Nat}
    (T : Table q a b) (c : Configuration q a b)
    (rows : ∀ i x y,(T i x y).writeA=x) :
    ∀ t,(run T c t).tapeA=c.tapeA := by
  intro t
  have echo {d : Nat} (w : Int→Fin d) (z : Int) : overwrite w z (w z)=w := by
    funext i
    by_cases same:i=z <;> simp [overwrite,same]
  induction t with
  | zero=>rfl
  | succ t ih=>
    let y:=run T c t
    change overwrite y.tapeA y.headA (T y.state (y.tapeA y.headA) (y.tapeB y.headB)).writeA=c.tapeA
    rw [rows,echo]
    exact ih

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual two-sided Bp author only writes the designated B
guide field. Its A word is echoed by all corner, signed reverse,
and header rows of the same literal fixed Bp table. -/
theorem texActualBpWholeIngressAEchoRowsMaterial {a b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (n : Nat) (longLo longHi shortLo shortHi : Fin a→Bool) :
    ∀ q x y,(texRefinedActualReverseTwoSidedBpBank hg h0 hc hb hp hB hbody hret n longLo longHi shortLo shortHi q x y).writeA=x := by
  let width:=4*(n+2)+16
  let rawB:=TexFixedArithFullB p b
  let D:=TexEpochRecordGuideSize g*rawB
  let gr:=texEpochRecordGuidePos hg
  let corner : Table 2 a D:=texRefinedActualBpRightCornerTable (a:=a) hg h0 hc hb hp hB hbody hret
  let raw : Table width a rawB:=texRefinedActualReverseExpandedPlacement (b:=rawB) n longLo longHi shortLo shortHi
  let guided : Table width a D:=texOriginalFixedGuidePlaneOldTable gr raw
  let reverse : Table width a D:=texRefinedActualBpClearGuidedRow hg h0 hc hb hp hB hbody hret guided
  let header : Table 3 a D:=texRefinedActualReverseBpHeaderTable (a:=a) hg h0 hc hb hp hB hbody hret
  have keepCorner : ∀ i x y,(corner i x y).writeA=x := by
    intro i x y
    exact texActualBpCornerWriteAEchoMaterial hg h0 hc hb hp hB hbody hret i x y
  have keepReverse : ∀ i x y,(reverse i x y).writeA=x := by
    intro i x y
    have cleared : (reverse i x y).writeA=(guided i x y).writeA :=
      texActualBpClearGuidedWriteAFieldMaterial (q:=width) (a:=a) (b:=b) (p:=p) (g:=g)
        hg h0 hc hb hp hB hbody hret guided i x y
    let inner : Fin rawB:=stationarySlotOld gr y
    have projected : (guided i x y).writeA=(raw i x inner).writeA :=
      texActualBpGuideOldWriteAFieldMaterial (q:=width) (a:=a) (b:=rawB) gr raw i x y
    have echo : (raw i x inner).writeA=x :=
      texActualBpReverseExpandedAEchoMaterial (a:=a) (b:=rawB) n longLo longHi shortLo shortHi i x inner
    exact cleared.trans (projected.trans echo)
  have keepHeader : ∀ i x y,(header i x y).writeA=x := by
    intro i x y
    exact texActualBpHeaderWriteAEchoMaterial hg h0 hc hb hp hB hbody hret i x y
  let start : Fin width:=⟨0,by dsimp [width]; omega⟩
  let first : Table (2+width) a D:=phaseSpliceTable corner reverse (1:Fin 2) start
  let stop : Fin (2+width):=phaseSpliceNewMode 2 (⟨width-1,by dsimp [width]; omega⟩ : Fin width)
  let complete : Table ((2+width)+3) a D:=phaseSpliceTable first header stop (0:Fin 3)
  have same : texRefinedActualReverseTwoSidedBpBank (a:=a) hg h0 hc hb hp hB hbody hret n longLo longHi shortLo shortHi=complete := rfl
  have keepFirst : ∀ i x y,(first i x y).writeA=x :=
    texActualBpPhaseSpliceWriteAEchoMaterial corner reverse (1:Fin 2) start keepCorner keepReverse
  rw [same]
  exact texActualBpPhaseSpliceWriteAEchoMaterial first header stop (0:Fin 3) keepFirst keepHeader

end TwoTapes.Physical.Preparation
