module

public import WindowTexFixedAExponentConservativeLift
public import WindowUnaryShortTwoRewind
public import WindowPhysicalConservativePhaseSplice

public section

namespace TwoTapes.Physical.Preparation

open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Read the real e-token B shelf and stage it on the fresh A track,
then rewind both measured heads before the original B-header exit.
The returned pose and e-token A chart are consequences of the same
paid (3e)-tick physical trace. -/
theorem texExponentDonorCopyAndReanchor {a b : Nat} (ha : 0<a) (live low high : Fin b → Bool)
    (c : Configuration 2 (TexChildHeaderAlphabet a) b) (e : Nat) (pos : 0<e) (entry : c.state=0)
    (chart : ∀ i<e, let w := c.tapeB (c.headB+Int.ofNat i);
      live w=true ∧ low w=decide (i=0) ∧ high w=decide (i+1=e))
    (ownsA ownsB writeExponentA : Int → Prop)
    (readB : ∀ i<e, ownsB (c.headB+Int.ofNat i))
    (writeA : ∀ i<e, ownsA (c.headA+Int.ofNat i) ∧ writeExponentA (c.headA+Int.ofNat i)) :
    let H := texChildHeaderPackedWriter ha
    let copy := texExponentDonorCopyToA ha low high
    let rewind := unaryShortTwoRewindTable H.first low
    let R := run (phaseSpliceTable copy rewind (1 : Fin 2) (0 : Fin 4)) (phaseSpliceOldCfg 4 c)
    let final := R (e+(e+e))
    final.state=phaseSpliceNewMode 2 (3 : Fin 4) ∧
    final.headA=c.headA ∧ final.headB=c.headB ∧ final.tapeB=c.tapeB ∧
    (∀ z, texHeaderBody ha (final.tapeA z)=texHeaderBody ha (c.tapeA z)) ∧
    (∀ z : Int, (∀ i<e, z≠c.headA+Int.ofNat i) → final.tapeA z=c.tapeA z) ∧
    (∀ i<e, let w := final.tapeA (c.headA+Int.ofNat i)
      H.token w=true ∧ H.first w=decide (i=0) ∧ H.last w=decide (i+1=e)) := by
  intro H copy rewind R final
  obtain ⟨frames,early,hit,marks⟩ :=
    texExponentDonorCopyToAMeasured ha live low high c e pos entry chart ownsA ownsB writeExponentA readB writeA
  let staged := run copy c e
  let start4 := phaseSpliceView (0 : Fin 4) staged
  let start2 := phaseSpliceView (0 : Fin 2) staged
  obtain ⟨highA,highB,keptB,_,_,_,body,exterior⟩ := frames e (Nat.le_refl _)
  rw [Nat.min_eq_right (Nat.sub_le _ _)] at highA highB
  have markA (i : Nat) (hi : i<e) : H.first (start2.tapeA (c.headA+Int.ofNat i))=decide (i=0) :=
    (marks i hi).2.1
  have markB (i : Nat) (hi : i<e) : low (start2.tapeB (c.headB+Int.ofNat i))=decide (i=0) := by
    change low (staged.tapeB (c.headB+Int.ofNat i))=_
    rw [show staged.tapeB=c.tapeB from keptB]
    exact (chart i hi).2.1
  obtain ⟨_,back,done,lowA,lowB⟩ :=
    unaryShortTwoRewind H.first low start2 c.headA c.headB e pos rfl highA highB markA markB
      ownsA ownsB (fun i h => (writeA i h).1) readB
  have seed : phaseSpliceOldCfg 2 start2=start4 := rfl
  have splice := runPhaseSpliceAtFirst copy rewind (1 : Fin 2) (0 : Fin 4) c e hit
    (fun t h => by rw [early t h]; decide)
  have shift := splice.2 (e+e-1)
  rw [show e+e-1+1=e+e by omega] at shift
  have actual : final=phaseSpliceNewCfg 2 (run rewind start4 (e+e)) := shift
  rw [actual,←seed]
  obtain ⟨_,_,keepA,keepB,_,_⟩ := back e pos (Nat.le_refl _)
  have aSame : (run rewind (phaseSpliceOldCfg 2 start2) (e+e)).tapeA=staged.tapeA := keepA
  have bSame : (run rewind (phaseSpliceOldCfg 2 start2) (e+e)).tapeB=staged.tapeB := keepB
  refine ⟨congrArg (phaseSpliceNewMode 2) done,lowA,lowB,bSame.trans keptB,?_,?_,?_⟩
  · intro z
    change texHeaderBody ha ((run rewind (phaseSpliceOldCfg 2 start2) (e+e)).tapeA z)=_
    rw [aSame]
    exact body z
  · intro z h
    change (run rewind (phaseSpliceOldCfg 2 start2) (e+e)).tapeA z=_
    rw [aSame]
    exact exterior z h
  · intro i hi
    change H.token ((run rewind (phaseSpliceOldCfg 2 start2) (e+e)).tapeA (c.headA+Int.ofNat i))=true ∧
      H.first ((run rewind (phaseSpliceOldCfg 2 start2) (e+e)).tapeA (c.headA+Int.ofNat i))=decide (i=0) ∧
      H.last ((run rewind (phaseSpliceOldCfg 2 start2) (e+e)).tapeA (c.headA+Int.ofNat i))=decide (i+1=e)
    rw [aSame]
    exact marks i hi

end TwoTapes.Physical.Preparation
