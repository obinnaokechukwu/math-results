module
public import WindowTexActualR6EpochSentinelCallerMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualEpochMeasuredBankAppend

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Every actual global epoch-bank row lies beyond the old core.
The genuine producer-aware appended sentinel therefore cannot
retag it as a startup/home row. All earlier raw epoch rows are
lifted exactly, and the original stationary terminal dispatch is
preserved as a real paid row. This applies to all eight actual
members of the one fixed epoch-bank list, not an assumed trace. -/
theorem texActualEpochSentinelBankRowsMaterial {q a b opening closing : Nat}
    (core : Table q (2*a) b) (caller : Fin b → Fin 4) (token : Fin b → Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*a) b opening closing)
    (peek rootEntry zero producerOld liveOld doneOld : Fin q)
    (home low : Fin a → Bool)
    (D : TexActualEpochStaticBankMaterial q (texActualEpochGlobalExtraMaterial opening closing) (2*a) b)
    (present : D∈texActualEpochGlobalBanksMaterial T) :
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let prod:=phaseSpliceOldMode E producerOld
    let live:=phaseSpliceOldMode E liveOld
    let done:=phaseSpliceOldMode E doneOld
    let S:=texActualEpochSentinelTableMaterial core caller token T peek rootEntry zero prod live done home low
    let mode:=fun i : Fin D.size=>Fin.castSucc (texActualEpochStaticBankModeMaterial D i)
    Function.Injective mode ∧
    (∀ i,mode i≠texActualEpochSentinelOldModeMaterial opening closing zero) ∧
    (∀ i x y,i≠D.terminal → let row:=D.table i x y;
      S (mode i) x y=⟨mode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) ∧
    (∀ x y,S (mode D.terminal) x y=⟨Fin.castSucc D.next,x,y,.stay,.stay⟩) :=by
  intro E prod live done S mode
  let raw:=texActualEpochGlobalCallerTableMaterial core caller token T peek rootEntry zero
  obtain ⟨injective,apartZero,allRows,terminal⟩:=
    texActualEpochGlobalCallerBankRawRowsMaterial core caller token T peek rootEntry zero D present
  have outside (i : Fin D.size) (j : Fin q) : texActualEpochStaticBankModeMaterial D i≠phaseSpliceOldMode E j :=by
    intro eq
    have value:=congrArg Fin.val eq
    rw [texActualEpochStaticBankModeValMaterial] at value
    change q+D.offset+i.val=j.val at value
    have bound:=j.isLt
    omega
  have rawLift (i : Fin D.size) (x : Fin (2*a)) (y : Fin b) :
      let row:=raw (texActualEpochStaticBankModeMaterial D i) x y
      S (mode i) x y=⟨Fin.castSucc row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ :=
    texActualProducerAwareAppendOtherRow raw prod live done home low (texActualEpochStaticBankModeMaterial D i) x y
      (outside i producerOld) (outside i liveOld)
  refine ⟨?_,?_,?_,?_⟩
  · intro i j eq
    apply injective
    apply Fin.ext
    exact congrArg (fun v : Fin (q+E+1)=>v.val) eq
  · intro i eq
    apply apartZero i
    apply Fin.ext
    exact congrArg (fun v : Fin (q+E+1)=>v.val) eq
  · intro i x y notStop row
    have step:=rawLift i x y
    change S (mode i) x y=⟨Fin.castSucc (raw (texActualEpochStaticBankModeMaterial D i) x y).state,
      (raw (texActualEpochStaticBankModeMaterial D i) x y).writeA,(raw (texActualEpochStaticBankModeMaterial D i) x y).writeB,
      (raw (texActualEpochStaticBankModeMaterial D i) x y).moveA,(raw (texActualEpochStaticBankModeMaterial D i) x y).moveB⟩ at step
    have actual : raw (texActualEpochStaticBankModeMaterial D i) x y=texActualEpochStaticBankRowMaterial D i x y :=allRows i x y
    rw [actual] at step
    unfold texActualEpochStaticBankRowMaterial at step
    rw [ite_eq_right notStop] at step
    exact step
  · intro x y
    have step:=rawLift D.terminal x y
    change S (mode D.terminal) x y=⟨Fin.castSucc (raw (texActualEpochStaticBankModeMaterial D D.terminal) x y).state,
      (raw (texActualEpochStaticBankModeMaterial D D.terminal) x y).writeA,(raw (texActualEpochStaticBankModeMaterial D D.terminal) x y).writeB,
      (raw (texActualEpochStaticBankModeMaterial D D.terminal) x y).moveA,(raw (texActualEpochStaticBankModeMaterial D D.terminal) x y).moveB⟩ at step
    have actual : raw (texActualEpochStaticBankModeMaterial D D.terminal) x y=⟨D.next,x,y,.stay,.stay⟩ :=terminal x y
    rw [actual] at step
    exact step

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal local measured bank mounted on the actual epoch then
sentinel table. A local first terminal is reached after `paid`
ticks with full-tape equality at every prefix. The separate
original global terminal dispatch is one actual echo/stay tick;
its real successor and cost are both retained. No future trace
is hypothesized, and the local cut is not a global I4 proof. -/
theorem texActualEpochSentinelBankPaidMaterial {q a b opening closing : Nat}
    (core : Table q (2*a) b) (caller : Fin b → Fin 4) (token : Fin b → Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*a) b opening closing)
    (peek rootEntry zero producerOld liveOld doneOld : Fin q)
    (home low : Fin a → Bool)
    (D : TexActualEpochStaticBankMaterial q (texActualEpochGlobalExtraMaterial opening closing) (2*a) b)
    (present : D∈texActualEpochGlobalBanksMaterial T)
    (c : Configuration D.size (2*a) b) (paid : Nat) (ownsA ownsB : Int → Prop)
    (measured : TexEpochMeasuredBankCut D.table c paid D.terminal ownsA ownsB) :
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let prod:=phaseSpliceOldMode E producerOld
    let live:=phaseSpliceOldMode E liveOld
    let done:=phaseSpliceOldMode E doneOld
    let S:=texActualEpochSentinelTableMaterial core caller token T peek rootEntry zero prod live done home low
    let mode:=fun i : Fin D.size=>Fin.castSucc (texActualEpochStaticBankModeMaterial D i)
    let cfg:=fun d : Configuration D.size (2*a) b=>
      (⟨mode d.state,d.tapeA,d.tapeB,d.headA,d.headB⟩ : Configuration (q+E+1) (2*a) b)
    let R:=run D.table c
    let P:=run S (cfg c)
    (∀ t≤paid,P t=cfg (R t)) ∧
    (∀ t≤paid,(P t).state≠texActualEpochSentinelOldModeMaterial opening closing zero) ∧
    (P paid).state=mode D.terminal ∧
    P (paid+1)=⟨Fin.castSucc D.next,(R paid).tapeA,(R paid).tapeB,(R paid).headA,(R paid).headB⟩ ∧
    ∀ t≤paid+1,ownsA (P t).headA ∧ ownsB (P t).headB :=by
  intro E prod live done S mode cfg R P
  obtain ⟨_injective,apart,rows,terminal⟩:=
    texActualEpochSentinelBankRowsMaterial core caller token T peek rootEntry zero producerOld liveOld doneOld home low D present
  have same : ∀ t≤paid,P t=cfg (R t) :=by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have ht' : t<paid :=ht
      have prior:=ih ht'.le
      change step S (P t)=cfg (step D.table (R t))
      rw [prior]
      let d:=R t
      change step S (cfg d)=cfg (step D.table d)
      have row : S (mode d.state) (d.tapeA d.headA) (d.tapeB d.headB)=
          ⟨mode (D.table d.state (d.tapeA d.headA) (d.tapeB d.headB)).state,
            (D.table d.state (d.tapeA d.headA) (d.tapeB d.headB)).writeA,
            (D.table d.state (d.tapeA d.headA) (d.tapeB d.headB)).writeB,
            (D.table d.state (d.tapeA d.headA) (d.tapeB d.headB)).moveA,
            (D.table d.state (d.tapeA d.headA) (d.tapeB d.headB)).moveB⟩ :=
        rows d.state (d.tapeA d.headA) (d.tapeB d.headB) (measured.first t ht')
      unfold step
      dsimp only [cfg]
      rw [row]
  have stop : (R paid).state=D.terminal :=measured.hit
  have final : P (paid+1)=⟨Fin.castSucc D.next,(R paid).tapeA,(R paid).tapeB,(R paid).headA,(R paid).headB⟩ :=by
    change step S (P paid)=_
    rw [same paid le_rfl]
    let d:=R paid
    change step S (cfg d)=⟨Fin.castSucc D.next,d.tapeA,d.tapeB,d.headA,d.headB⟩
    have row : S (mode d.state) (d.tapeA d.headA) (d.tapeB d.headB)=⟨Fin.castSucc D.next,d.tapeA d.headA,d.tapeB d.headB,.stay,.stay⟩ :=by
      have actual : d.state=D.terminal :=stop
      rw [actual]
      exact terminal _ _
    have echo {n : Nat} (w : Int → Fin n) (z : Int) : overwrite w z (w z)=w :=by
      funext i
      by_cases eq:i=z <;> simp [overwrite,eq]
    unfold step
    dsimp only [cfg]
    rw [row]
    change (⟨Fin.castSucc D.next,overwrite d.tapeA d.headA (d.tapeA d.headA),overwrite d.tapeB d.headB (d.tapeB d.headB),
      d.headA+0,d.headB+0⟩ : Configuration (q+E+1) (2*a) b)=_
    rw [echo d.tapeA d.headA,echo d.tapeB d.headB,Int.add_zero,Int.add_zero]
  refine ⟨same,?_,?_,final,?_⟩
  · intro t ht
    rw [same t ht]
    exact apart (R t).state
  · rw [same paid le_rfl]
    change mode (R paid).state=mode D.terminal
    rw [stop]
  · intro t ht
    by_cases before:t≤paid
    · rw [same t before]
      exact measured.visited t before
    · have date : t=paid+1 :=by omega
      rw [date,final]
      exact measured.visited paid le_rfl

end TwoTapes.Physical.Preparation
