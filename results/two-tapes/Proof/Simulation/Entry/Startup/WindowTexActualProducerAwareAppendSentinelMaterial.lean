module
public import WindowTexRefinedActualSentinelAHomeRows
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Local entry has four logical controls but only one genuinely new
physical control: producer, old unseen home seek, new seen seek,
old done. The producer executes the first actual home paint/seek
row, not an extra quiet tick. This is new material, not a recovered
historical sentinel implementation. -/
def texActualSentinelEntryOldMode (i : Fin 4) : Fin 3 :=
  if i=0 ∨ i=1 then 0 else if i=2 then 1 else 2

def texActualSentinelEntryTarget (i : Fin 3) : Fin 4 :=
  if i=0 then 1 else if i=1 then 2 else 3

theorem texActualSentinelEntryTargetProjects (i : Fin 3) :
    texActualSentinelEntryOldMode (texActualSentinelEntryTarget i)=i := by
  by_cases h0:i=0
  · subst i
    rfl
  · by_cases h1:i=1
    · subst i
      rfl
    · have h2:i=2 := by
        apply Fin.ext
        have lo:i.val≠0:=fun e=>h0 (Fin.ext e)
        have mid:i.val≠1:=fun e=>h1 (Fin.ext e)
        have hi:=i.isLt
        omega
      subst i
      rfl

def texActualSentinelEntryTable {a b : Nat} (home low : Fin a→Bool) :
    Table 4 (2*a) b :=
  fun i x y =>
    let row := texRefinedSentinelAHomeTable home low (texActualSentinelEntryOldMode i) x y
    ⟨texActualSentinelEntryTarget row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩

def texActualProducerSentinelMode {q : Nat} (producer homeLive homeDone : Fin q)
    (i : Fin 4) : Fin (q+1) :=
  if i=0 then Fin.castSucc producer else if i=1 then Fin.castSucc homeLive
  else if i=2 then Fin.last q else Fin.castSucc homeDone

def texActualProducerSentinelOldMode {q : Nat} (homeLive : Fin q) (i : Fin (q+1)) : Fin q :=
  if h:i.val<q then ⟨i.val,h⟩ else homeLive

theorem texActualProducerSentinelOldModeCastSucc {q : Nat} (homeLive i : Fin q) :
    texActualProducerSentinelOldMode homeLive (Fin.castSucc i)=i := by
  unfold texActualProducerSentinelOldMode
  have hi : (Fin.castSucc i).val<q := i.isLt
  calc
    (if h:(Fin.castSucc i).val<q then (⟨(Fin.castSucc i).val,h⟩ : Fin q) else homeLive)
        = (⟨(Fin.castSucc i).val,hi⟩ : Fin q) := dite_eq_left hi
    _=i := Fin.ext rfl

theorem texActualProducerSentinelLastApart {q : Nat} (i : Fin q) :
    Fin.last q≠Fin.castSucc i := by
  intro eq
  have h:=congrArg Fin.val eq
  change q=i.val at h
  have bound:=i.isLt
  omega

/-- Actual producer and old unseen mode execute the same first
sentinel rule. Seen mode is the single appended state. Any other
old row (including the old terminal's outgoing corner row) is
preserved bytewise in the old-state embedding. -/
def texActualProducerAwareAppendSentinelTable {q a b : Nat}
    (S : Table q (2*a) b) (producer homeLive homeDone : Fin q)
    (home low : Fin a→Bool) : Table (q+1) (2*a) b :=
  fun i x y =>
    if i=Fin.castSucc producer ∨ i=Fin.castSucc homeLive ∨ i=Fin.last q then
      let which : Fin 3 := if i=Fin.last q then 1 else 0
      let row:=texRefinedSentinelAHomeTable home low which x y
      ⟨texActualProducerSentinelMode producer homeLive homeDone (texActualSentinelEntryTarget row.state),
        row.writeA,row.writeB,row.moveA,row.moveB⟩
    else
      let row:=S (texActualProducerSentinelOldMode homeLive i) x y
      ⟨Fin.castSucc row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩

theorem texActualProducerAwareAppendOtherRow {q a b : Nat}
    (S : Table q (2*a) b) (producer homeLive homeDone : Fin q)
    (home low : Fin a→Bool) (i : Fin q) (x : Fin (2*a)) (y : Fin b)
    (notProducer:i≠producer) (notLive:i≠homeLive) :
    let row:=S i x y
    texActualProducerAwareAppendSentinelTable S producer homeLive homeDone home low (Fin.castSucc i) x y=
      ⟨Fin.castSucc row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro row
  unfold texActualProducerAwareAppendSentinelTable
  have np : Fin.castSucc i≠Fin.castSucc producer :=
    fun e=>notProducer (Fin.ext (congrArg (fun w : Fin (q+1)=>w.val) e))
  have nl : Fin.castSucc i≠Fin.castSucc homeLive :=
    fun e=>notLive (Fin.ext (congrArg (fun w : Fin (q+1)=>w.val) e))
  have na : Fin.castSucc i≠Fin.last q := (texActualProducerSentinelLastApart i).symm
  rw [ite_eq_right (fun h=>h.elim np (fun h'=>h'.elim nl na)),texActualProducerSentinelOldModeCastSucc]

theorem texActualProducerAwareAppendEntryRow {q a b : Nat}
    (S : Table q (2*a) b) (producer homeLive homeDone : Fin q)
    (home low : Fin a→Bool) (i : Fin 4) (x : Fin (2*a)) (y : Fin b) (live:i≠3) :
    let row:=texActualSentinelEntryTable home low i x y
    texActualProducerAwareAppendSentinelTable S producer homeLive homeDone home low
      (texActualProducerSentinelMode producer homeLive homeDone i) x y=
      ⟨texActualProducerSentinelMode producer homeLive homeDone row.state,
        row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro row
  have pApart : Fin.castSucc producer≠Fin.last q := (texActualProducerSentinelLastApart producer).symm
  have lApart : Fin.castSucc homeLive≠Fin.last q := (texActualProducerSentinelLastApart homeLive).symm
  by_cases h0:i=0
  · subst i
    simp [row,texActualProducerSentinelMode,texActualProducerAwareAppendSentinelTable,
      texActualSentinelEntryTable,texActualSentinelEntryOldMode,pApart]
  · by_cases h1:i=1
    · subst i
      simp [row,texActualProducerSentinelMode,texActualProducerAwareAppendSentinelTable,
        texActualSentinelEntryTable,texActualSentinelEntryOldMode,lApart]
    · have h2:i=2 := by
        apply Fin.ext
        have v0:i.val≠0:=fun e=>h0 (Fin.ext e)
        have v1:i.val≠1:=fun e=>h1 (Fin.ext e)
        have v3:i.val≠3:=fun e=>live (Fin.ext e)
        have cap:=i.isLt
        omega
      subst i
      simp [row,texActualProducerSentinelMode,texActualProducerAwareAppendSentinelTable,
        texActualSentinelEntryTable,texActualSentinelEntryOldMode]

def texActualSentinelEntryProject {a b : Nat} (c : Configuration 4 (2*a) b) :
    Configuration 3 (2*a) b :=
  ⟨texActualSentinelEntryOldMode c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩

theorem texActualSentinelEntryStepProjects {a b : Nat} (home low : Fin a→Bool)
    (c : Configuration 4 (2*a) b) :
    texActualSentinelEntryProject (step (texActualSentinelEntryTable home low) c)=
      step (texRefinedSentinelAHomeTable home low) (texActualSentinelEntryProject c) := by
  let row:=texRefinedSentinelAHomeTable home low (texActualSentinelEntryOldMode c.state)
    (c.tapeA c.headA) (c.tapeB c.headB)
  change (⟨texActualSentinelEntryOldMode (texActualSentinelEntryTarget row.state),
    overwrite c.tapeA c.headA row.writeA,overwrite c.tapeB c.headB row.writeB,
    c.headA+row.moveA.delta,c.headB+row.moveB.delta⟩ : Configuration 3 (2*a) b)=
    ⟨row.state,overwrite c.tapeA c.headA row.writeA,overwrite c.tapeB c.headB row.writeB,
    c.headA+row.moveA.delta,c.headB+row.moveB.delta⟩
  rw [texActualSentinelEntryTargetProjects]

/-- There is exactly the original A3 paint/seek work count; the
initial producer has no extra pause or movement. Same complete
physical tapes and heads, with just local mode representation. -/
theorem texActualSentinelEntryRunProjects {a b : Nat} (home low : Fin a→Bool)
    (c : Configuration 4 (2*a) b) (t : Nat) :
    texActualSentinelEntryProject (run (texActualSentinelEntryTable home low) c t)=
      run (texRefinedSentinelAHomeTable home low) (texActualSentinelEntryProject c) t := by
  induction t with
  | zero=>rfl
  | succ t ih=>
    exact (texActualSentinelEntryStepProjects home low
      (run (texActualSentinelEntryTable home low) c t)).trans
      (congrArg (step (texRefinedSentinelAHomeTable home low)) ih)

def texActualProducerSentinelMountCfg {q a b : Nat} (producer homeLive homeDone : Fin q)
    (c : Configuration 4 (2*a) b) : Configuration (q+1) (2*a) b :=
  ⟨texActualProducerSentinelMode producer homeLive homeDone c.state,
    c.tapeA,c.tapeB,c.headA,c.headB⟩

theorem texActualProducerSentinelMountedStep {q a b : Nat}
    (S : Table q (2*a) b) (producer homeLive homeDone : Fin q)
    (home low : Fin a→Bool) (c : Configuration 4 (2*a) b) (live:c.state≠3) :
    step (texActualProducerAwareAppendSentinelTable S producer homeLive homeDone home low)
      (texActualProducerSentinelMountCfg producer homeLive homeDone c)=
    texActualProducerSentinelMountCfg producer homeLive homeDone
      (step (texActualSentinelEntryTable home low) c) := by
  let row:=texActualSentinelEntryTable home low c.state (c.tapeA c.headA) (c.tapeB c.headB)
  let actual:=texActualProducerAwareAppendSentinelTable S producer homeLive homeDone home low
    (texActualProducerSentinelMode producer homeLive homeDone c.state)
    (c.tapeA c.headA) (c.tapeB c.headB)
  have eq:actual=⟨texActualProducerSentinelMode producer homeLive homeDone row.state,
    row.writeA,row.writeB,row.moveA,row.moveB⟩ :=
    texActualProducerAwareAppendEntryRow S producer homeLive homeDone home low
      c.state (c.tapeA c.headA) (c.tapeB c.headB) live
  change (⟨actual.state,overwrite c.tapeA c.headA actual.writeA,
    overwrite c.tapeB c.headB actual.writeB,c.headA+actual.moveA.delta,c.headB+actual.moveB.delta⟩ :
    Configuration (q+1) (2*a) b)=
    ⟨texActualProducerSentinelMode producer homeLive homeDone row.state,overwrite c.tapeA c.headA row.writeA,
      overwrite c.tapeB c.headB row.writeB,c.headA+row.moveA.delta,c.headB+row.moveB.delta⟩
  rw [eq]

/-- Same actual containing table for every prefix before the local
old home terminal. The condition is a local run's genuine first-hit
condition, not an assumed global callback or reconstructed trace. -/
theorem texActualProducerSentinelMountedRun {q a b : Nat}
    (S : Table q (2*a) b) (producer homeLive homeDone : Fin q)
    (home low : Fin a→Bool) (c : Configuration 4 (2*a) b)
    (t : Nat) (past:∀ n<t,(run (texActualSentinelEntryTable home low) c n).state≠3) :
    run (texActualProducerAwareAppendSentinelTable S producer homeLive homeDone home low)
      (texActualProducerSentinelMountCfg producer homeLive homeDone c) t=
    texActualProducerSentinelMountCfg producer homeLive homeDone
      (run (texActualSentinelEntryTable home low) c t) := by
  induction t with
  | zero=>rfl
  | succ t ih=>
    have hp:∀ n<t,(run (texActualSentinelEntryTable home low) c n).state≠3 :=
      fun n hn=>past n (Nat.lt_trans hn (Nat.lt_succ_self t))
    have hit:=past t (Nat.lt_succ_self t)
    change step (texActualProducerAwareAppendSentinelTable S producer homeLive homeDone home low)
      (run (texActualProducerAwareAppendSentinelTable S producer homeLive homeDone home low)
        (texActualProducerSentinelMountCfg producer homeLive homeDone c) t)=_
    rw [ih hp]
    exact texActualProducerSentinelMountedStep S producer homeLive homeDone home low
      (run (texActualSentinelEntryTable home low) c t) hit

end TwoTapes.Physical.Preparation
