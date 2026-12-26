module
public import WindowTexActualR6FirstDirectIngressBankMaterial
public import WindowTexActualFirstIngressChoiceBankMaterial
public import WindowTexActualR6StartupRightCornerLocalRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Before a real handoff is reached, the literal finite splice is
the old configuration image at each paid tick. This is used only
at the actual selector boundary: it does not postulate a return or
future execution. -/
theorem texActualFirstIngressOldSpliceBeforeCutMaterial {n m a b : Nat}
    (T : Table n a b) (U : Table m a b) (gate : Fin n) (launch : Fin m)
    (c : Configuration n a b) (paid : Nat)
    (earlier : ∀ t<paid,(run T c t).state≠gate) :
    ∀ t≤paid,
      run (phaseSpliceTable T U gate launch) (phaseSpliceOldCfg m c) t=
        phaseSpliceOldCfg m (run T c t) := by
  intro t cap
  induction t with
  | zero => rfl
  | succ t ih =>
    have pre : t<paid := (Nat.lt_succ_self t).trans_le cap
    let y:=run T c t
    have row := texActualPhaseSpliceOldOtherRowMaterial T U gate launch
      y.state (y.tapeA y.headA) (y.tapeB y.headB) (earlier t pre)
    change step (phaseSpliceTable T U gate launch)
      (run (phaseSpliceTable T U gate launch) (phaseSpliceOldCfg m c) t)=
      phaseSpliceOldCfg m (step T (run T c t))
    rw [ih pre.le]
    change step (phaseSpliceTable T U gate launch) (phaseSpliceOldCfg m y)=
      phaseSpliceOldCfg m (step T y)
    unfold step phaseSpliceOldCfg
    dsimp only at row ⊢
    rw [row]

/-- The actual fixed four-bank ingress executes the already measured
stage, then pays exactly its stationary short-high selector once.
Both positive and zero alternatives are allocated in the same
literal table; the selected state is read from the true staged
short-ruler chart, not supplied. The earlier and terminal stage facts
are the concrete measured stage outputs. -/
theorem texActualFirstIngressChoicePrefixMountedMaterial {k a b : Nat}
    (C : TexActualR6FirstDirectFixedBanksMaterial k a b)
    (high : Fin a→Bool)
    (choice : C.choose=texActualFirstIngressChoiceTableMaterial high)
    (c : Configuration (texActualR6FirstDirectStageModeCountMaterial k) a b)
    (paid e : Nat)
    (earlier : ∀ t<paid,(run C.stage c t).state≠
      phaseSpliceNewMode 2 (phaseSpliceNewMode 15 (Fin.last (11*k))))
    (hit : (run C.stage c paid).state=
      phaseSpliceNewMode 2 (phaseSpliceNewMode 15 (Fin.last (11*k))))
    (chart : ∀ i<2^e,high ((run C.stage c paid).tapeA
      ((run C.stage c paid).headA+Int.ofNat i))=decide (i+1=2^e))
    (ownsA ownsB : Int→Prop)
    (visits : ∀ t≤paid,ownsA (run C.stage c t).headA ∧ ownsB (run C.stage c t).headB) :
    let n:=texActualR6FirstDirectStageModeCountMaterial k
    let full:=texActualR6FirstDirectFixedIngressTableMaterial C
    let R:=run full (phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 c)))
    let y:=run C.stage c paid
    let picked : Configuration 3 a b:=⟨if e=0 then 1 else 2,y.tapeA,y.tapeB,y.headA,y.headB⟩
    (∀ t≤paid,R t=phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35
      (phaseSpliceOldCfg 3 (run C.stage c t)))) ∧
    R (paid+1)=phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceNewCfg n picked)) ∧
    ∀ t≤paid+1,ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro n full R y picked
  let stageDone:=phaseSpliceNewMode 2 (phaseSpliceNewMode 15 (Fin.last (11*k)))
  let read:=phaseSpliceTable C.stage C.choose stageDone (0:Fin 3)
  let readSeed:=phaseSpliceOldCfg 3 c
  let Q:=run read readSeed
  let positiveGate:=phaseSpliceNewMode n (2:Fin 3)
  let pos:=phaseSpliceTable read C.positive positiveGate (0:Fin 35)
  let posSeed:=phaseSpliceOldCfg 35 readSeed
  let P:=run pos posSeed
  let zeroGate:=phaseSpliceOldMode 35 (phaseSpliceNewMode n (1:Fin 3))
  let seed:=phaseSpliceView (0:Fin 3) y
  have stepChoice : run C.choose seed 1=picked := by
    rw [choice]
    exact texActualFirstIngressChoiceTablePaidMaterial high seed rfl e chart
  obtain ⟨stagePre,stageTail⟩:=runPhaseSpliceAtFirst C.stage C.choose stageDone (0:Fin 3) c paid hit earlier
  have choiceAt : Q (paid+1)=phaseSpliceNewCfg n picked := (stageTail 0).trans (congrArg (phaseSpliceNewCfg n) stepChoice)
  have positiveEarlier : ∀ t<paid+1,(Q t).state≠positiveGate := by
    intro t ht bad
    have h : Q t=phaseSpliceOldCfg 3 (run C.stage c t) := stagePre t (by omega)
    rw [h] at bad
    have v:=congrArg Fin.val bad
    change (run C.stage c t).state.val=n+2 at v
    have bound:=(run C.stage c t).state.isLt
    change (run C.stage c t).state.val<n at bound
    omega
  have positivePre : ∀ t≤paid+1,P t=phaseSpliceOldCfg 35 (Q t) :=
    texActualFirstIngressOldSpliceBeforeCutMaterial read C.positive positiveGate (0:Fin 35)
      readSeed (paid+1) positiveEarlier
  have zeroEarlier : ∀ t<paid+1,(P t).state≠zeroGate := by
    intro t ht bad
    rw [positivePre t (by omega)] at bad
    have h : Q t=phaseSpliceOldCfg 3 (run C.stage c t) := stagePre t (by omega)
    rw [h] at bad
    have v:=congrArg Fin.val bad
    change (run C.stage c t).state.val=n+1 at v
    have bound:=(run C.stage c t).state.isLt
    change (run C.stage c t).state.val<n at bound
    omega
  have zeroPre : ∀ t≤paid+1,R t=phaseSpliceOldCfg 13 (P t) :=
    texActualFirstIngressOldSpliceBeforeCutMaterial pos C.zero zeroGate (0:Fin 13)
      posSeed (paid+1) zeroEarlier
  have prefixRun (t : Nat) (cap : t≤paid) : R t=phaseSpliceOldCfg 13
      (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 (run C.stage c t))) := by
    rw [zeroPre t (by omega),positivePre t (by omega)]
    exact congrArg (fun q=>phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 q)) (stagePre t cap)
  have selected : R (paid+1)=phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceNewCfg n picked)) := by
    rw [zeroPre (paid+1) le_rfl,positivePre (paid+1) le_rfl,choiceAt]
  refine ⟨prefixRun,selected,?_⟩
  intro t cap
  by_cases old:t≤paid
  · rw [prefixRun t old]
    exact visits t old
  · have time:t=paid+1 := by omega
    rw [time,selected]
    exact visits paid le_rfl

end TwoTapes.Physical.Preparation
