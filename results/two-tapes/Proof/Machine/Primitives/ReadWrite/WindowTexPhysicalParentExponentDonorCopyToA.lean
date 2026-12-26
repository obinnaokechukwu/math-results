module

public import WindowTexChildHeaderPackedClassifier
public import WindowUnaryRulerAlternation
public import WindowUnaryRulerSingleCopyCore
import WindowUnaryRulerSingleCopyMeasured

@[expose] public section

namespace TwoTapes.Physical.Preparation

open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texExponentDonorCopyCodec {a b : Nat} (ha : 0<a) (lowB highB : Fin b → Bool) :
    RulerDoubleCodec b (TexChildHeaderAlphabet a) a where
  lowA := lowB
  highA := highB
  lowB := (texChildHeaderPackedWriter ha).first
  highB := (texChildHeaderPackedWriter ha).last
  keptB := texHeaderBody ha
  putB := texHeaderPut ha
  outLow := fun w f l => ((texChildHeaderPackedWriter ha).exact w f l).2.1
  outHigh := fun w f l => ((texChildHeaderPackedWriter ha).exact w f l).2.2.1
  outKept := fun w f l => ((texChildHeaderPackedWriter ha).exact w f l).2.2.2

/-- Copy the entire measured exponent from the real current B shelf to a
fresh A track at the same entrances. Nothing about e is encoded in the
control. A's original packed word and all B words remain intact. -/
def texExponentDonorCopyToA {a b : Nat} (ha : 0<a) (lowB highB : Fin b → Bool) :
    Table 2 (TexChildHeaderAlphabet a) b :=
  rulerSwapTable (rulerSingleCopyTable (texExponentDonorCopyCodec ha lowB highB))

theorem texExponentDonorCopyToAMeasured {a b : Nat} (ha : 0<a) (live low high : Fin b → Bool)
    (c : Configuration 2 (TexChildHeaderAlphabet a) b) (e : Nat) (pos : 0<e) (entry : c.state=0)
    (chart : ∀ i<e, let w := c.tapeB (c.headB+Int.ofNat i);
      live w=true ∧ low w=decide (i=0) ∧ high w=decide (i+1=e))
    (ownsA ownsB writeExponentA : Int → Prop)
    (readB : ∀ i<e, ownsB (c.headB+Int.ofNat i))
    (writeA : ∀ i<e, ownsA (c.headA+Int.ofNat i) ∧ writeExponentA (c.headA+Int.ofNat i)) :
    let H := texChildHeaderPackedWriter ha
    let R := run (texExponentDonorCopyToA ha low high) c
    (∀ t≤e, let x := R t
      x.headA=c.headA+Int.ofNat (min t (e-1)) ∧ x.headB=c.headB+Int.ofNat (min t (e-1)) ∧
      x.tapeB=c.tapeB ∧ ownsA x.headA ∧ ownsB x.headB ∧ writeExponentA x.headA ∧
      (∀ z, texHeaderBody ha (x.tapeA z)=texHeaderBody ha (c.tapeA z)) ∧
      (∀ z : Int, (∀ i<t, z≠c.headA+Int.ofNat i) → x.tapeA z=c.tapeA z)) ∧
    (∀ t<e, (R t).state=0) ∧ (R e).state=1 ∧
    (∀ i<e, let w := (R e).tapeA (c.headA+Int.ofNat i)
      H.token w=true ∧ H.first w=decide (i=0) ∧ H.last w=decide (i+1=e)) := by
  intro H R
  let D := texExponentDonorCopyCodec ha low high
  let original := rulerSwapCfg c
  have certified : rulerSourceCertified D e original :=
    ⟨fun i h => (chart i h).2.1,fun i h => (chart i h).2.2⟩
  obtain ⟨frames,prior,done⟩ :=
    rulerSingleCopyMeasured D e original pos entry certified ownsB ownsA writeExponentA readB writeA
  have same (t : Nat) : R t=rulerSwapCfg (run (rulerSingleCopyTable D) original t) :=
    rulerSwapRun (rulerSingleCopyTable D) original t
  refine ⟨?_,?_,?_,?_⟩
  · intro t h
    rw [same t]
    obtain ⟨frame,ob,oa,write,kept⟩ := frames t h
    exact ⟨frame.atB,frame.atA,frame.heldA,oa,ob,write,kept,frame.exterior⟩
  · intro t h
    rw [same t]
    exact prior t h
  · rw [same e]
    exact done
  · intro i h
    rw [same e]
    have exactWord := ((frames e (Nat.le_refl _)).1).written i h
    change (run (rulerSingleCopyTable D) original e).tapeB (c.headA+Int.ofNat i)=
      H.put (c.tapeA (c.headA+Int.ofNat i)) (decide (i=0)) (decide (i+1=e)) at exactWord
    change H.token ((run (rulerSingleCopyTable D) original e).tapeB (c.headA+Int.ofNat i))=true ∧
      H.first ((run (rulerSingleCopyTable D) original e).tapeB (c.headA+Int.ofNat i))=decide (i=0) ∧
      H.last ((run (rulerSingleCopyTable D) original e).tapeB (c.headA+Int.ofNat i))=decide (i+1=e)
    rw [exactWord]
    have ink := H.exact (c.tapeA (c.headA+Int.ofNat i)) (decide (i=0)) (decide (i+1=e))
    exact ⟨ink.1,ink.2.1,ink.2.2.1⟩

end TwoTapes.Physical.Preparation
