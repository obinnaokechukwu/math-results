module
public import WindowTexActualFirstAcquiredSlicesMaterial
public import WindowTexActualCausalStrictSlotDatumMaterial
public import WindowTexActualStrictSlotPaidProperAvoidanceMaterial
public import WindowTexActualVirtualEventChronologyMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- One actual first recursive slot from the already acquired first
pre/strict-child/two-caller slices and the actual quiet post. This
uses the same earned child tree and row list; no future slot or
independently selected recursive certificate. All parent fences and
proper avoidance are tied to those exact measured physical dates. -/
theorem texActualFirstCausalSlotFromAcquiredSlicesMaterial
    {q u v a b k g:Nat}{OA:Type}
    (S:Table q a b) (zero returned:Fin q) (launch:Fin u) (high:Fin a→Bool)
    (unit:OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (read:Fin b→Fin k→Fin g) (marked:Fin b→Fin k→Bool)
    (permanentA:Option (TexTwoTapeOriginalWord a b)→OA)
    (epochStart price exponent row slots prePaid childPaid resetPaid postPaid K SB:Nat)
    (A1 Bp Bc:Int)
    (parent child childFinish:Configuration q a b)
    (ctrl virt:Fin v) (ord co cur ord' co' cur':Nat)
    (lat lat':Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (logical out:TexActualVirtualRecordMaterial k g) (tree:ClockTree)
    (childRows postRows:List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (ownsA ownsB:Int→Prop)
    (y:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g)) (TexTwoTapeOriginalWord a b)
      (OriginalPaperParallelAction k (Fin g)))
    (fence:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g)) (TexTwoTapeOriginalWord a b)
      (OriginalPaperParallelAction k (Fin g))→Prop) :
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let x:=texActualNonrootPhysicalWrap (u:=u) parent ctrl ord co cur lat
    let start:=texActualNonrootPhysicalWrap (u:=u) child ctrl ord co cur lat
    let resumedPhysical:=run S childFinish 2
    let _stop:=texActualNonrootPhysicalWrap (u:=u) childFinish virt ord' co' cur' lat'
    let resumed:=texActualNonrootPhysicalWrap (u:=u) resumedPhysical virt ord' co' cur' lat'
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let _preRows:=texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction k (Fin g)) (Reply:=Fin k→Fin g) (run S parent) cur ord 0 prePaid
    let _callerRows:=texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction k (Fin g)) (Reply:=Fin k→Fin g) (run S childFinish) cur' ord' 0 2
    let proper:=TexActualWrappedFrameAtReturned returned A1 Bp
    TexActualFirstAcquiredSlicesMaterial S P source coins read marked permanentA A1 Bc exponent K SB prePaid childPaid resetPaid
      parent child childFinish ctrl virt ord co cur ord' co' cur' lat lat' logical out childRows ownsA ownsB →
    child.headB=Bc →
    Work postPaid resumed=some (y,postRows) →
    texActualPhysicalEventTrace postRows=[] →
    (∀ t≤prePaid,∀ z rs,Work t x=some (z,rs)→fence z) →
    (∀ t≤childPaid+2,∀ z rs,Work t start=some (z,rs)→fence z ∧ ¬proper z) →
    (∀ t≤postPaid,∀ z rs,Work t resumed=some (z,rs)→fence z) →
    (∀ t<prePaid,∀ z rs,Work t x=some (z,rs)→¬proper z) →
    (∀ t<postPaid,∀ z rs,Work t resumed=some (z,rs)→¬proper z) →
    cur=epochStart+(row*slots+0)*2^exponent → cur'=cur+2^exponent → ord'=ord+2^exponent →
    texActualTreeBegin tree=0 → texActualTreeStop tree=childPaid →
    ClockTree.TexActualExponentCertificate source epochStart price exponent (row*slots+0) tree →
    ∃ d:TexActualCausalFrameSlotDatumMaterial
      (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)) (Fin k→Fin g),
      d.prePaid=prePaid ∧ d.childPaid=childPaid ∧ d.postPaid=postPaid ∧ d.tree=tree ∧
      Work (d.prePaid+2+d.postPaid+d.childPaid) x=some (y,d.rows) ∧
      texActualVirtualRun source (2^exponent) x.cursor logical=some (out,d.reports) ∧
      texActualExpectedEvents source x.cursor d.reports=some (texActualPhysicalEventTrace d.rows) ∧
      (∀t≤d.prePaid+2+d.postPaid+d.childPaid,∀ z rs,Work t x=some (z,rs)→fence z) ∧
      TexActualCausalStrictSlotChildEvidenceMaterial P source coins read marked epochStart price exponent row slots 0
        (x,logical) (y,out) d ∧
      (∀t<d.prePaid+2+d.postPaid+d.childPaid,∀ z rs,Work t x=some (z,rs)→¬proper z) :=by
  intro P x start resumedPhysical stop resumed Work preRows callerRows proper acquired pose post postQuiet preFence childFence postFence preAvoid postAvoid
    sourceAt cursorAt ordinalAt beginAt stopAt cert
  obtain ⟨childEq,pre,_,slices⟩:=acquired
  obtain ⟨childWork,caller,_,childExit,strictExit,_,_,_,_,_,_⟩:=slices
  have reached:Work prePaid x=some (start,preRows):=by
    have h:=(pre prePaid le_rfl)
    change Work prePaid x=some (texActualNonrootPhysicalWrap (u:=u) (run S parent prePaid) ctrl ord co cur lat,preRows) at h
    rw [←childEq] at h
    exact h
  have childExit':TexActualVirtualExitMaterial source (2^exponent) cur (child.headB+Int.ofNat exponent)
      read marked child childFinish logical out childRows:=by rw [pose]; exact childExit
  have strictExit':TexActualVirtualExitMaterial source (2^exponent) cur (child.headB+Int.ofNat exponent)
      read marked child resumedPhysical logical out (childRows++callerRows):=by rw [pose]; exact strictExit
  have preQuiet:texActualPhysicalEventTrace preRows=[]:=
    texActualQuietWorkNoVirtualEvents (k:=k) (g:=g) (run S parent) cur ord 0 prePaid
  obtain ⟨d,hPre,hChild,hPost,hTree,whole,virtual,events,allFence,evidence,_,_,_⟩:=
    texActualCausalStrictSlotDatumMaterial S zero returned launch high unit source coins read marked epochStart price exponent row slots 0
      prePaid childPaid postPaid child childFinish resumedPhysical ctrl virt ord co cur ord' co' cur' lat lat' x y
      logical out tree preRows childRows callerRows postRows fence reached childWork caller post preQuiet postQuiet preFence
      (fun t ht z rs run=>(childFence t ht z rs run).1) postFence childExit' strictExit' sourceAt cursorAt ordinalAt beginAt stopAt cert
  have strictWork:Work (childPaid+2) start=some (resumed,childRows++callerRows):=
    texUnitOriginalRunWorkJoin (originalPaperPreDriver P) source coins childPaid 2 start stop resumed childRows callerRows childWork caller
  have avoid:=texActualStrictSlotPaidProperAvoidanceMaterial (originalPaperPreDriver P) source coins prePaid childPaid postPaid
    x start resumed y preRows (childRows++callerRows) postRows proper reached strictWork post preAvoid
    (fun t ht z rs run=>(childFence t ht.le z rs run).2) postAvoid
  rw [←hPre,←hChild,←hPost] at avoid
  exact ⟨d,hPre,hChild,hPost,hTree,whole,virtual,events,allFence,evidence,avoid⟩

end TwoTapes.Physical.Preparation
