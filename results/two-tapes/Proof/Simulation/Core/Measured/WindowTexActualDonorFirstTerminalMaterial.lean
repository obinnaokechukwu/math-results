module
public import WindowTexPhysicalParentExponentDonorCopyReanchor
public import WindowUnaryShortTwoRewindFirstDone
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- First arrival at copy-plus-dual-rewind mode 5. -/
theorem texExponentDonorFirstTerminal {a b : Nat} (ha : 0<a) (live low high : Fin b → Bool)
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
    (∀ t<e+(e+e), (R t).state≠phaseSpliceNewMode 2 (3 : Fin 4)) ∧
    final.state=phaseSpliceNewMode 2 (3 : Fin 4) := by
  intro H copy rewind R final
  obtain ⟨frames,early,hit,marks⟩ :=
    texExponentDonorCopyToAMeasured ha live low high c e pos entry chart ownsA ownsB writeExponentA readB writeA
  let staged := run copy c e
  let start2 := phaseSpliceView (0 : Fin 2) staged
  obtain ⟨highA,highB,keptB,_,_,_,_,_⟩ := frames e (Nat.le_refl _)
  rw [Nat.min_eq_right (Nat.sub_le _ _)] at highA highB
  have markA (i : Nat) (hi : i<e) : H.first (start2.tapeA (c.headA+Int.ofNat i))=decide (i=0) :=
    (marks i hi).2.1
  have markB (i : Nat) (hi : i<e) : low (start2.tapeB (c.headB+Int.ofNat i))=decide (i=0) := by
    change low (staged.tapeB (c.headB+Int.ofNat i))=_
    rw [show staged.tapeB=c.tapeB from keptB]
    exact (chart i hi).2.1
  obtain ⟨rewindDone,rewindEarly⟩ :=
    unaryShortTwoRewindFirstDone H.first low start2 c.headA c.headB e pos rfl highA highB markA markB
      ownsA ownsB (fun i h => (writeA i h).1) readB
  have splice := runPhaseSpliceAtFirst copy rewind (1 : Fin 2) (0 : Fin 4) c e hit
    (fun t h => by rw [early t h]; decide)
  have joined (t : Nat) (ht : 0<t) :
      R (e+t)=phaseSpliceNewCfg 2 (run rewind (phaseSpliceOldCfg 2 start2) t) := by
    have eq := splice.2 (t-1)
    rw [show t-1+1=t by omega] at eq
    exact eq
  refine ⟨?_,?_⟩
  · intro t h
    by_cases old : t≤e
    · have hold : R t=phaseSpliceOldCfg 4 (run copy c t) := splice.1 t old
      rw [hold]
      intro bad
      have val := congrArg Fin.val bad
      change (run copy c t).state.val=5 at val
      have narrow := (run copy c t).state.isLt
      omega
    · let j := t-e
      have hp : 0<j := by omega
      have hs : j<e+e := by omega
      have clock : e+j=t := by omega
      rw [←clock,joined j hp]
      intro bad
      have eq := congrArg Fin.val bad
      change 2+(run rewind (phaseSpliceOldCfg 2 start2) j).state.val=5 at eq
      apply rewindEarly j hs
      apply Fin.ext
      change (run rewind (phaseSpliceOldCfg 2 start2) j).state.val=3
      omega
  · change (R (e+(e+e))).state=_
    rw [joined (e+e) (by omega)]
    exact congrArg (phaseSpliceNewMode 2) rewindDone

end TwoTapes.Physical.Preparation
