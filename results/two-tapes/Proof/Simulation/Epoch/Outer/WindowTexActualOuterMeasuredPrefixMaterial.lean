module
public import WindowTexActualOuterMeasuredEpochBlockMaterial
public import WindowTexActualOuterEpochEnlargedArenaGrantsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Finite chronological root invoices only. The list contains
only trees elected from actual completed epochs. -/
def texActualOuterEpochInvoiceListFromMaterial (price : Nat) : Nat→List ClockTree→Nat
  | _,[]=>0
  | j,t::ts=>texActualOuterEpochChargeMaterial price j t+texActualOuterEpochInvoiceListFromMaterial price (j+1) ts

theorem texActualOuterEpochInvoiceListAppendMaterial (price j : Nat) (trees : List ClockTree) (next : ClockTree) :
    texActualOuterEpochInvoiceListFromMaterial price j (trees++[next])=
      texActualOuterEpochInvoiceListFromMaterial price j trees+texActualOuterEpochChargeMaterial price (j+trees.length) next :=by
  induction trees generalizing j with
  | nil => simp [texActualOuterEpochInvoiceListFromMaterial]
  | cons t rest ih =>
    simp only [List.cons_append,List.length_cons,texActualOuterEpochInvoiceListFromMaterial]
    rw [ih (j+1)]
    have date : j+1+rest.length=j+(rest.length+1):=by omega
    rw [date,Nat.add_assoc]

def TexActualOuterEpochHeadFenceMaterial (origin : Fin 2→Int) (arena s : Nat) (heads : Fin 2→Int) : Prop :=
  ∀ i,TexActualOuterEpochArenaWithinMaterial (origin i) arena (2^s) (heads i)

theorem texActualOuterEpochHeadFenceGrowMaterial (origin : Fin 2→Int) (arena s : Nat) (heads : Fin 2→Int)
    (old : TexActualOuterEpochHeadFenceMaterial origin arena s heads) :
    TexActualOuterEpochHeadFenceMaterial origin arena (s+1) heads :=by
  have scale : 2^s≤2^(s+1):=by rw [Nat.pow_succ]; omega
  have cap : Int.ofNat (arena*2^s)≤Int.ofNat (arena*2^(s+1)):=Int.ofNat_le.mpr (Nat.mul_le_mul_left arena scale)
  intro i
  have h:=old i
  change origin i-Int.ofNat (arena*2^s)≤heads i∧heads i≤origin i+Int.ofNat (arena*2^s) at h
  change origin i-Int.ofNat (arena*2^(s+1))≤heads i∧heads i≤origin i+Int.ofNat (arena*2^(s+1))
  omega

/-- A finite prefix ending at the real closed boundary after s
epochs, all on one actual P/source/coins. It carries only actual
finite trees; nothing is asserted about not-yet-reached epochs. -/
structure TexActualOuterMeasuredPrefixMaterial {Q Sym : Type} {k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (price arena s paid : Nat) (origin : Fin 2→Int)
    (start finish : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (initial current : TexActualVirtualRecordMaterial k g) (reports : List (Fin k→Fin g)) (trees : List ClockTree) : Prop where
  actualWork : texUnitOriginalRunWork (originalPaperPreDriver P) source coins paid start=some (finish,rows)
  actualVirtual : texActualVirtualRun source (epochTotal s) 0 initial=some (current,reports)
  actualEvents : texActualExpectedEvents source 0 reports=some (texActualPhysicalEventTrace rows)
  startCursor : start.cursor=0
  startOrdinal : start.work.header.ordinal=0
  finishCursor : finish.cursor=epochTotal s
  finishOrdinal : finish.work.header.ordinal=epochTotal s
  prefixFence : ∀ t≤paid,∀ here before,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (here,before) →
    TexActualOuterEpochHeadFenceMaterial origin arena s here.work.header.heads
  reportFence : ∀ row∈rows,TexActualOuterEpochHeadFenceMaterial origin arena s row.workHeadsBefore
  charged : paid≤texActualOuterEpochInvoiceListFromMaterial price 0 trees
  treeCount : trees.length=s
  treeCert : ∀ j<s,∀ tree,trees[j]?=some tree→ClockTree.TexActualExponentCertificate source (epochTotal j) price j 0 tree

/-- True zero-work boundary, prior to the actually paid cold
initializer. Initial input representation is a separate local
physical theorem, not inferred from this empty Work. -/
theorem texActualOuterMeasuredPrefixEmptyMaterial {Q Sym : Type} {k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (price arena : Nat) (origin : Fin 2→Int)
    (start : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (logical : TexActualVirtualRecordMaterial k g)
    (cursor : start.cursor=0) (ordinal : start.work.header.ordinal=0)
    (initialFence : TexActualOuterEpochHeadFenceMaterial origin arena 0 start.work.header.heads) :
    TexActualOuterMeasuredPrefixMaterial P source coins price arena 0 0 origin start start [] logical logical [] [] :=by
  refine ⟨rfl,rfl,rfl,cursor,ordinal,cursor,ordinal,?_,?_,Nat.zero_le _,rfl,?_⟩
  · intro t ht here before actual
    have zero : t=0:=by omega
    subst t
    have eq : (start,([] : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))))=(here,before):=Option.some.inj actual
    have state : start=here:=congrArg Prod.fst eq
    rw [←state]
    exact initialFence
  · intro row present
    simp at present
  · intro j h
    exact (Nat.not_lt_zero j h).elim

/-- Extend the actual prefix by exactly one actually measured
epoch on its own attained same physical/virtual boundary.
No future child or arbitrary trace is supplied. The actual
chronological root tree is appended and every earlier
certificate retained unchanged. -/
theorem texActualOuterMeasuredPrefixAppendMaterial {Q Sym : Type} {k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (price arena s oldPaid newPaid : Nat) (origin : Fin 2→Int)
    (start mid finish : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (oldRows newRows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (initial current output : TexActualVirtualRecordMaterial k g)
    (oldReports newReports : List (Fin k→Fin g)) (trees : List ClockTree) (tree : ClockTree)
    (old : TexActualOuterMeasuredPrefixMaterial P source coins price arena s oldPaid origin start mid oldRows initial current oldReports trees)
    (next : TexActualOuterMeasuredEpochBlockMaterial P source coins price s newPaid mid finish newRows current output newReports tree
      (TexActualOuterEpochHeadFenceMaterial origin arena s)) :
    TexActualOuterMeasuredPrefixMaterial P source coins price arena (s+1) (oldPaid+newPaid) origin start finish
      (oldRows++newRows) initial output (oldReports++newReports) (trees++[tree]) :=by
  let M:=originalPaperPreDriver P
  let F:=fun x : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g))=>
    TexActualOuterEpochHeadFenceMaterial origin arena s x.work.header.heads
  have joined:=texActualRunWorkJoinEveryPrefixMaterial M source coins oldPaid newPaid start mid finish oldRows newRows F
    old.actualWork next.actualWork old.prefixFence next.prefixFence
  have secondVirtual : texActualVirtualRun source (2^s) (0+epochTotal s) current=some (output,newReports):=by
    simpa only [Nat.zero_add] using next.actualVirtual
  have virtual : texActualVirtualRun source (epochTotal (s+1)) 0 initial=some (output,oldReports++newReports):=
    texActualVirtualRunJoin source (epochTotal s) (2^s) 0 initial current output oldReports newReports old.actualVirtual secondVirtual
  have len:=(texActualVirtualRunLengthAndHeadEnvelope source (epochTotal s) 0 initial current oldReports old.actualVirtual).1
  have secondEvents : texActualExpectedEvents source (0+oldReports.length) newReports=some (texActualPhysicalEventTrace newRows):=by
    rw [Nat.zero_add,len]
    exact next.actualEvents
  have events:=texActualExpectedEventsJoin source 0 oldReports newReports _ _ old.actualEvents secondEvents
  have eventTrace : texActualExpectedEvents source 0 (oldReports++newReports)=some (texActualPhysicalEventTrace (oldRows++newRows)):=by
    rw [texActualPhysicalEventTraceAppend]
    exact events
  have larger (t : Nat) (ht : t≤oldPaid+newPaid) (here : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
      (rs : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
      (atRun : texUnitOriginalRunWork M source coins t start=some (here,rs)) :
      TexActualOuterEpochHeadFenceMaterial origin arena (s+1) here.work.header.heads:=
    texActualOuterEpochHeadFenceGrowMaterial origin arena s _ (joined.2 t ht here rs atRun)
  have bill : oldPaid+newPaid≤texActualOuterEpochInvoiceListFromMaterial price 0 (trees++[tree]):=by
    rw [texActualOuterEpochInvoiceListAppendMaterial,old.treeCount,Nat.zero_add]
    exact Nat.add_le_add old.charged next.charged
  refine ⟨joined.1,virtual,eventTrace,old.startCursor,old.startOrdinal,next.finishCursor,next.finishOrdinal,larger,
    texActualRunWorkReportHeadFenceMaterial M source coins (oldPaid+newPaid) start finish (oldRows++newRows) joined.1
      (TexActualOuterEpochHeadFenceMaterial origin arena (s+1)) larger,bill,?_,?_⟩
  · rw [List.length_append,List.length_singleton,old.treeCount]
  · intro j hj t atTree
    by_cases prior:j<s
    · have h : j<trees.length:=by rw [old.treeCount]; exact prior
      rw [List.getElem?_append_left h] at atTree
      exact old.treeCert j prior t atTree
    · have date:j=s:=by omega
      subst j
      have h:s≥trees.length:=by rw [old.treeCount]
      rw [List.getElem?_append_right h,old.treeCount,Nat.sub_self] at atTree
      have same : tree=t:=Option.some.inj atTree
      subst t
      exact next.rootCertificate

end TwoTapes.Physical.Preparation
