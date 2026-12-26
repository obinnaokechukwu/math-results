module
public import WindowTexActualEitherTerminalMeasuredJoinGrantMaterial
public import WindowTexActualEpochMeasuredBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Join either genuinely reached old terminal to one actual
measured next bank from its exact attained physical configuration.
Only physical visit ownership is asserted; no B-write authority
is inferred merely from ownership. -/
theorem texActualEitherTerminalMeasuredAppendMaterial {u v a b : Nat}
    (old : Table u a b) (next : Table v a b) (g0 g1 : Fin u) (launch stop : Fin v)
    (c : Configuration u a b) (d n : Nat) (np : 0<n) (ownsA ownsB : Int→Prop)
    (hit : (run old c d).state=g0∨(run old c d).state=g1)
    (early : ∀ t<d,(run old c t).state≠g0∧(run old c t).state≠g1)
    (visits : ∀ t≤d,ownsA (run old c t).headA∧ownsB (run old c t).headB)
    (measured : TexEpochMeasuredBankCut next (phaseSpliceView launch (run old c d)) n stop ownsA ownsB) :
    let T:=texActualEitherTerminalSpliceMaterial old next g0 g1 launch
    let seed:=phaseSpliceOldCfg v c
    TexEpochMeasuredBankCut T seed (d+n) (phaseSpliceNewMode u stop) ownsA ownsB ∧
    run T seed (d+n)=phaseSpliceNewCfg u (run next (phaseSpliceView launch (run old c d)) n) := by
  intro T seed
  obtain ⟨first,finish,allVisits,_⟩:=texActualEitherTerminalMeasuredJoinGrantMaterial old next g0 g1 launch stop c d n np
    ownsA ownsB ownsB hit early visits measured.first measured.visited (fun t h=>(measured.visited t h.le).2)
  refine ⟨⟨first,?_,allVisits⟩,finish⟩
  rw [finish]
  exact congrArg (phaseSpliceNewMode u) measured.hit

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact actual all-lane prefix followed by its already measured final10.
The measured old stop and next first stop are on the same literal two-terminal
splice, with physical tape echoes and the attained A2/W+m pose. The scalar bill
is discharged independently of concrete lane-table elaboration. -/
theorem texActualInitialAllLaneFinal10AppendMaterial {u a b : Nat}
    (lanePrefix : Table u a b) (last : Table 10 a b) (g0 g1 : Fin u)
    (prefixSeed : Configuration u a b) (prefixPaid K k L m : Nat)
    (A2 Wm : Int) (ownsA ownsB : Int→Prop)
    (hit : (run lanePrefix prefixSeed prefixPaid).state=g0∨(run lanePrefix prefixSeed prefixPaid).state=g1)
    (early : ∀ t<prefixPaid,(run lanePrefix prefixSeed t).state≠g0∧(run lanePrefix prefixSeed t).state≠g1)
    (visits : ∀ t≤prefixPaid,ownsA (run lanePrefix prefixSeed t).headA∧ownsB (run lanePrefix prefixSeed t).headB)
    (prefixCap : prefixPaid≤k*((7*K+2*(k+10)+2*k+114)*L)) :
    let prefixOut:=run lanePrefix prefixSeed prefixPaid
    let lastPaid:=(4*L+1)+(m+m)+(K*m+1)
    TexEpochMeasuredBankCut last (phaseSpliceView (0:Fin 10) prefixOut) lastPaid 9 ownsA ownsB →
    lastPaid≤(K+6)*L →
    run last (phaseSpliceView (0:Fin 10) prefixOut) lastPaid=⟨9,prefixOut.tapeA,prefixOut.tapeB,A2,Wm⟩ →
    let T:=texActualEitherTerminalSpliceMaterial lanePrefix last g0 g1 (0:Fin 10)
    let seed:=phaseSpliceOldCfg 10 prefixSeed
    let paid:=prefixPaid+lastPaid
    let R:=run T seed
    let stop : Fin (u+10):=⟨u+10-1,by omega⟩
    TexEpochMeasuredBankCut T seed paid stop ownsA ownsB ∧
    paid≤(k*(7*K+2*(k+10)+2*k+114)+K+6)*L ∧
    (R paid).tapeA=prefixOut.tapeA ∧ (R paid).tapeB=prefixOut.tapeB ∧
    (R paid).headA=A2 ∧ (R paid).headB=Wm := by
  intro prefixOut lastPaid lastCut lastClock lastPose T seed paid R stop
  have pos : 0<lastPaid := (Nat.succ_pos (4*L)).trans_le
    ((Nat.le_add_right (4*L+1) (m+m)).trans (Nat.le_add_right _ (K*m+1)))
  obtain ⟨wholeCut,finish⟩:=texActualEitherTerminalMeasuredAppendMaterial lanePrefix last g0 g1 0 9
    prefixSeed prefixPaid lastPaid pos ownsA ownsB hit early visits lastCut
  have stopEq : phaseSpliceNewMode u (9:Fin 10)=stop := by
    apply Fin.ext
    change u+9=u+10-1
    omega
  rw [stopEq] at wholeCut
  have exactFinish : R paid=phaseSpliceNewCfg u (run last (phaseSpliceView (0:Fin 10) prefixOut) lastPaid) := finish
  have clock : paid≤(k*(7*K+2*(k+10)+2*k+114)+K+6)*L := by
    change prefixPaid+lastPaid≤_
    have sum:=Nat.add_le_add prefixCap lastClock
    rw [show k*(7*K+2*(k+10)+2*k+114)+K+6=
      k*(7*K+2*(k+10)+2*k+114)+(K+6) by omega,Nat.add_mul,Nat.mul_assoc]
    exact sum
  refine ⟨wholeCut,clock,?_,?_,?_,?_⟩
  · rw [exactFinish,lastPose]; rfl
  · rw [exactFinish,lastPose]; rfl
  · rw [exactFinish,lastPose]; rfl
  · rw [exactFinish,lastPose]; rfl

end TwoTapes.Physical.Preparation
