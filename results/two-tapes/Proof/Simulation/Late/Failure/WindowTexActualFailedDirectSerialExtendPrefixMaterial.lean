module
public import WindowTexOriginalFailedDirectSerialActualLaneRun
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Extend actual paid serial custody by one truly measured lane,
whose physical entry is the reached serial image and whose first
producing row and per-prefix observations come from the lane proof.
The old prefix remains the same run; the new terminal is not assumed. -/
theorem texActualFailedDirectSerialExtendPrefixMaterial {k a b : Nat}
    (lane : Fin k→Table 11 a b) (seed : Configuration (11*k+1) a b)
    (i : Fin k) (laneSeed : Configuration 11 a b) (start paid : Nat)
    (ownsA ownsB : Int→Prop) (oldB : Int→Fin b) :
    let T:=texOriginalFailedDirectSerialTable lane
    let R:=run T seed
    (R start)=texOriginalFailedDirectSerialCfg i laneSeed →
    (∀ t<start,(R t).state.val<11*k) →
    (∀ t≤start,(R t).tapeB=oldB ∧ ownsA (R t).headA ∧ ownsB (R t).headB) →
    laneSeed.tapeB=oldB →
    (∀ t<paid,(run (lane i) laneSeed t).state≠10) →
    (∀ t≤paid,let x:=run (lane i) laneSeed t
      x.tapeB=laneSeed.tapeB ∧ ownsA x.headA ∧ ownsB x.headB) →
    (∀ t<start+paid,(R t).state.val<11*k) ∧
    ∀ t≤start+paid,(R t).tapeB=oldB ∧ ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro T R image first oldFacts sameB localFirst localFacts
  have add (u v : Nat) : R (u+v)=run T (R u) v := by
    induction v with
    | zero => rfl
    | succ v ih =>
      change step T (R (u+v))=step T (run T (R u) v)
      rw [ih]
  have replay (t : Nat) (cap : t≤paid) : R (start+t)=texOriginalFailedDirectSerialCfg i (run (lane i) laneSeed t) := by
    rw [add,image]
    exact texOriginalFailedDirectSerialActualLaneRun lane i laneSeed paid localFirst t cap
  constructor
  · intro t cap
    by_cases before : t<start
    · exact first t before
    · let u:=t-start
      have clock : start+u=t := by dsimp [u]; omega
      have uc : u<paid := by dsimp [u]; omega
      have frame : R t=texOriginalFailedDirectSerialCfg i (run (lane i) laneSeed u) := by rw [←clock,replay u uc.le]
      rw [frame]
      let q:=(run (lane i) laneSeed u).state
      have notDone : q.val≠10 := fun eq=>localFirst u uc (Fin.ext eq)
      change (texOriginalFailedDirectLaneImage i q).val<11*k
      unfold texOriginalFailedDirectLaneImage
      rw [ite_eq_right notDone]
      change 11*i.val+q.val<11*k
      have ib:=i.isLt
      have qb:=q.isLt
      omega
  · intro t cap
    by_cases before : t≤start
    · exact oldFacts t before
    · let u:=t-start
      have clock : start+u=t := by dsimp [u]; omega
      have uc : u≤paid := by dsimp [u]; omega
      have frame : R t=texOriginalFailedDirectSerialCfg i (run (lane i) laneSeed u) := by rw [←clock,replay u uc]
      rw [frame]
      obtain ⟨bHeld,a,b⟩ := localFacts u uc
      exact ⟨bHeld.trans sameB,a,b⟩

end TwoTapes.Physical.Preparation
