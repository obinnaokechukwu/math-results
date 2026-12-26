module
public import WindowTexPhysicalParentExponentDonorCopyReanchor
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- All actually paid head visits through the same copy and the same
dual rewind as the original copy-and-reanchor theorem. -/
theorem texActualDonorCopyReanchorVisitsMaterial {a b : Nat}
    (ha : 0<a) (live low high : Fin b → Bool)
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
    ∀ t≤e+(e+e),ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro H copy rewind R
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
  obtain ⟨forward,back,_,_,_⟩ :=
    unaryShortTwoRewind H.first low start2 c.headA c.headB e pos rfl highA highB markA markB
      ownsA ownsB (fun i h => (writeA i h).1) readB
  have splice := runPhaseSpliceAtFirst copy rewind (1 : Fin 2) (0 : Fin 4) c e hit
    (fun t h => by rw [early t h]; decide)
  intro t ht
  by_cases before : t≤e
  · have same : R t=phaseSpliceOldCfg 4 (run copy c t) := splice.1 t before
    rw [same]
    exact ⟨(frames t before).2.2.2.1,(frames t before).2.2.2.2.1⟩
  · let i:=t-e
    have ip : 0<i := by omega
    have ie : i≤e+e := by omega
    have shift := splice.2 (i-1)
    rw [show i-1+1=i by omega,show e+i=t by omega] at shift
    have same : R t=phaseSpliceNewCfg 2 (run rewind (phaseSpliceOldCfg 2 start2) i) := shift
    rw [same]
    by_cases first : i≤e
    · exact (forward i first).2.2.2.2
    · let j:=i-e
      have jp : 0<j := by omega
      have je : j≤e := by omega
      have sum : e+j=i := by omega
      have visits := (back j jp je).2.2.2.2
      rw [sum] at visits
      exact visits

end TwoTapes.Physical.Preparation
