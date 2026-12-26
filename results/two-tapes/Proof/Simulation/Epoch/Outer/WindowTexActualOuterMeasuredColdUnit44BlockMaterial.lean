module
public import WindowTexActualOuterMeasuredPrefixMaterial
public import WindowTexActualUnit13PackedWitnessMaterial
public import WindowTexActualUnit13EndpointFieldsMaterial
public import WindowTexActualColdUnit44MeasuredWorkJoinMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The actual cold root has 16 quiet opening rows, the unique
actual unit13 witness and 15 quiet closing rows. Extract its
original virtual events and elected tree from that same receipt,
not a second unit execution. The selected whole cold44 Work
must already be established. -/
theorem texActualOuterMeasuredColdUnit44BlockMaterial
    {q u v a b k g:Nat}{OA OB:Type}
    (S : Table q a b) (zero returned : Fin q)
    (launch : Fin u) (high : Fin a→Bool)
    (unit : OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (read : Fin b→Fin k→Fin g) (marked : Fin b→Fin k→Bool)
    (token : Fin b→Bool) (permanentA : Option (TexTwoTapeOriginalWord a b)→OA)
    (stationaryB : Option (TexTwoTapeOriginalWord a b)→OB) (recordLeft : Fin b→Bool)
    (price K SB arena : Nat) (priceEnough : 15≤price) (origin : Fin 2→Int)
    (A1 Bp : Int) (seed : Configuration q a b)
    (fixed : Fin v) (logical : TexActualVirtualRecordMaterial k g)
    (witness : TexActualUnit13RunWitnessMaterial q v a b k g) :
    let ownsA:=TexActualOuterEpochArenaWithinMaterial (origin 0) arena (2^0)
    let ownsB:=TexActualOuterEpochArenaWithinMaterial (origin 1) arena (2^0)
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let R:=run S seed
    let Q:=run S witness.finish
    let wrap (x : Configuration q a b):=texActualNonrootPhysicalWrap (u:=u) x fixed 0 0 0 none
    let after (x : Configuration q a b):=texActualNonrootPhysicalWrap (u:=u) x witness.virt witness.ord witness.coin witness.cursor witness.latch
    let allRows:=(texTwoTapeOriginalQuietReports R 0 0 0 16++witness.rows)++
      texTwoTapeOriginalQuietReports Q witness.cursor witness.ord 0 15
    TexActualUnit13EndpointMaterial P source coins returned read marked token permanentA stationaryB recordLeft
      0 price 0 K SB A1 Bp (R 16) logical fixed 0 0 0 none ownsA ownsB
      witness.finish witness.virt witness.ord witness.coin witness.cursor witness.latch witness.rows witness.logicalOut witness.tree →
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins 44 (wrap seed)=some (after (Q 15),allRows) →
    (∀ t≤44,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap seed)=some (z,rs) →
      ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1)) →
    ∃ reports,
      TexActualOuterMeasuredEpochBlockMaterial P source coins price 0 44 (wrap seed) (after (Q 15))
        allRows logical witness.logicalOut reports witness.tree (TexActualOuterEpochHeadFenceMaterial origin arena 0) ∧
      TexActualOuterMeasuredPrefixMaterial P source coins price arena 1 44 origin (wrap seed) (after (Q 15))
        allRows logical witness.logicalOut reports [witness.tree] :=by
  intro ownsA ownsB P R Q wrap after allRows actual work visits
  have fields:=texActualUnit13EndpointFieldsMaterial P source coins returned read marked token permanentA stationaryB recordLeft
    0 price 0 K SB A1 Bp (R 16) logical fixed 0 0 0 none ownsA ownsB
    witness.finish witness.virt witness.ord witness.coin witness.cursor witness.latch witness.rows witness.logicalOut witness.tree actual
  obtain ⟨_,_,_,_,exit,cur,ord,_,_,_,_,_,_,_,_,cert⟩:=fields
  obtain ⟨reports,virtual,events,_,_⟩:=exit
  have beforeQuiet:=texActualQuietWorkNoVirtualEvents (k:=k) (g:=g) R 0 0 0 16
  have afterQuiet:=texActualQuietWorkNoVirtualEvents (k:=k) (g:=g) Q witness.cursor witness.ord 0 15
  have allEvents : texActualExpectedEvents source (epochTotal 0) reports=some (texActualPhysicalEventTrace allRows):=by
    change texActualExpectedEvents source 0 reports=some (texActualPhysicalEventTrace
      ((texTwoTapeOriginalQuietReports R 0 0 0 16++witness.rows)++texTwoTapeOriginalQuietReports Q witness.cursor witness.ord 0 15))
    rw [texActualPhysicalEventTraceAppend,texActualPhysicalEventTraceAppend,beforeQuiet,afterQuiet,List.nil_append,List.append_nil]
    exact events
  have fence (t : Nat) (ht : t≤44) (here : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
        (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)))
      (rs : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
      (atRun : texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap seed)=some (here,rs)) :
      TexActualOuterEpochHeadFenceMaterial origin arena 0 here.work.header.heads:=by
    have owned:=visits t ht here rs atRun
    intro i
    by_cases first:i=0
    · rw [first]
      exact owned.1
    · have nz : i.val≠0:=fun eq=>first (Fin.ext eq)
      have bound:=i.isLt
      have second : i=1:=Fin.ext (by omega)
      rw [second]
      exact owned.2
  have cursor : (after (Q 15)).cursor=epochTotal (0+1):=cur
  have ordinal : (after (Q 15)).work.header.ordinal=epochTotal (0+1):=ord
  have charge : 44≤texActualOuterEpochChargeMaterial price 0 witness.tree:=by
    simp only [texActualOuterEpochChargeMaterial,ite_true]
    omega
  have block : TexActualOuterMeasuredEpochBlockMaterial P source coins price 0 44 (wrap seed) (after (Q 15))
      allRows logical witness.logicalOut reports witness.tree (TexActualOuterEpochHeadFenceMaterial origin arena 0):=
    ⟨work,virtual,allEvents,rfl,rfl,cursor,ordinal,fence,
      texActualRunWorkReportHeadFenceMaterial (originalPaperPreDriver P) source coins 44 (wrap seed) (after (Q 15)) allRows work
        (TexActualOuterEpochHeadFenceMaterial origin arena 0) fence,charge,cert⟩
  have startFence := fence 0 (by decide) (wrap seed) [] rfl
  have empty:=texActualOuterMeasuredPrefixEmptyMaterial P source coins price arena origin (wrap seed) logical rfl rfl startFence
  have added:=texActualOuterMeasuredPrefixAppendMaterial P source coins price arena 0 0 44 origin
    (wrap seed) (wrap seed) (after (Q 15)) [] allRows logical logical witness.logicalOut [] reports [] witness.tree empty block
  exact ⟨reports,block,added⟩

end TwoTapes.Physical.Preparation
