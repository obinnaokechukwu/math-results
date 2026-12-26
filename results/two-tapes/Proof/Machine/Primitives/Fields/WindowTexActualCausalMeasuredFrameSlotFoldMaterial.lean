module
public import WindowTexActualCausalReachedSlotPathMaterial
public import WindowTexActualRecursiveI4ExplicitDataMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The actual paid segment data: parent-only clocks, strict child
clock and the same actual report/event word and relative child tree. -/
structure TexActualCausalFrameSlotDatumMaterial (Report Reply : Type) where
  prePaid : Nat
  childPaid : Nat
  postPaid : Nat
  rows : List Report
  reports : List Reply
  tree : ClockTree

/-- Causal actual measured frame fold. The local constructor is called
only on the attained physical/logical state. Its actual Work, virtual
run, fence, same-child evidence and strictly smaller relative tree
are retained, not replaced by an independently elected future
endpoint. The original ordered native measured fold is then applied
to this genuinely constructed finite witness path. -/
theorem texActualCausalMeasuredFrameSlotFoldMaterial
    {k g : Nat} {Q Sym : Type}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (epochStart price parentExponent row : Nat) (positive : 0<parentExponent)
    (initial : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (logical : TexActualVirtualRecordMaterial k g) :
    let State:=TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g))
    let Report:=TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)
    let X:=State×TexActualVirtualRecordMaterial k g
    let D:=TexActualCausalFrameSlotDatumMaterial Report (Fin k→Fin g)
    let e:=parentExponent-decrement parentExponent
    let slots:=arity parentExponent
    let m:=(2:Nat)^e
    ∀ (I : Nat→X→Prop) (fence : State→Prop)
      (childEvidence : Nat→X→X→D→Prop),
    let edge:=fun (j : Nat) (x y : X) (d : D)=>
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins
        (d.prePaid+2+d.postPaid+d.childPaid) x.1=some (y.1,d.rows) ∧
      texActualVirtualRun source m x.1.cursor x.2=some (y.2,d.reports) ∧
      texActualExpectedEvents source x.1.cursor d.reports=some (texActualPhysicalEventTrace d.rows) ∧
      (∀ t≤d.prePaid+2+d.postPaid+d.childPaid,∀ z rs,
        texUnitOriginalRunWork (originalPaperPreDriver P) source coins t x.1=some (z,rs)→fence z) ∧
      childEvidence j x y d ∧
      texActualTreeBegin d.tree=0 ∧ texActualTreeStop d.tree=d.childPaid ∧
      ClockTree.TexActualExponentCertificate source epochStart price e (row*slots+j) d.tree
    I 0 (initial,logical) → fence initial →
    (∀ j,j<slots→∀ x,I j x→∃ y d,edge j x y d∧I (j+1) y) →
    e<parentExponent ∧
    ∃ (path : Nat→X) (data : Nat→D),
      path 0=(initial,logical) ∧ I slots (path slots) ∧
      (∀ j<slots,edge j (path j) (path (j+1)) (data j)) ∧
      let parentAt:=clockSum (fun j=>(data j).prePaid+2+(data j).postPaid)
      let childAt:=clockSum (fun j=>(data j).childPaid)
      ∃ rs vr,
        texUnitOriginalRunWork (originalPaperPreDriver P) source coins (parentAt slots+childAt slots) initial=some ((path slots).1,rs) ∧
        texActualVirtualRun source (slots*m) initial.cursor logical=some ((path slots).2,vr) ∧
        texActualExpectedEvents source initial.cursor vr=some (texActualPhysicalEventTrace rs) ∧
        (path slots).1.cursor=initial.cursor+slots*m ∧
        (path slots).1.work.header.ordinal=initial.work.header.ordinal+slots*m ∧
        (∀ t≤parentAt slots+childAt slots,∀ z runRows,
          texUnitOriginalRunWork (originalPaperPreDriver P) source coins t initial=some (z,runRows)→fence z) := by
  intro State Report X D e slots m I fence childEvidence edge base originFence step
  have strict : e<parentExponent := by
    change parentExponent-decrement parentExponent<parentExponent
    have drop : 1≤decrement parentExponent := decrement_at_least positive (by omega)
    omega
  refine ⟨strict,?_⟩
  let fill : D:=⟨0,0,0,[],[],.leaf 0 0⟩
  obtain ⟨path,data,origin,inv,edges⟩:=texActualCausalReachedSlotPathMaterial slots (initial,logical) fill I edge base step slots le_rfl
  refine ⟨path,data,origin,inv,edges,?_⟩
  intro parentAt childAt
  have parentStep (j : Nat) (_hj : j<slots) :
      parentAt (j+1)=parentAt j+(data j).prePaid+2+(data j).postPaid := by
    change clockSum (fun l=>(data l).prePaid+2+(data l).postPaid) (j+1)=
      clockSum (fun l=>(data l).prePaid+2+(data l).postPaid) j+(data j).prePaid+2+(data j).postPaid
    rw [clockSum]
    omega
  have childStep (j : Nat) (_hj : j<slots) : childAt (j+1)=childAt j+(data j).childPaid := rfl
  have originState : (path 0).1=initial := congrArg Prod.fst origin
  have originLogical : (path 0).2=logical := congrArg Prod.snd origin
  have fence0 : fence (path 0).1 := by rw [originState]; exact originFence
  obtain ⟨rs,vr,work,virtual,events,cur,ord,allFence⟩:=
    texActualMeasuredFrameOrderedSlotFoldMaterial P source coins m slots
      (fun j=>(path j).1) (fun j=>(path j).2)
      (fun j=>(data j).prePaid) (fun j=>(data j).childPaid) (fun j=>(data j).postPaid)
      parentAt childAt (fun j=>(data j).rows) (fun j=>(data j).reports) fence rfl rfl parentStep childStep
      (fun j h=>(edges j h).1) (fun j h=>(edges j h).2.1) (fun j h=>(edges j h).2.2.1)
      (fun j h=>(edges j h).2.2.2.1) fence0 slots le_rfl
  rw [originState] at work virtual events cur ord allFence
  rw [originLogical] at virtual
  exact ⟨rs,vr,work,virtual,events,cur,ord,allFence⟩

end TwoTapes.Physical.Preparation
