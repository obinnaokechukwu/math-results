module
public import WindowTexActualSelectedAllLanePhysicalObserverFoldMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- All original selected initial-lane positioning and guide-only
authors retain the permanent A observation and arbitrary raw-B
factored observation. Each literal guide put keeps the actual old
raw word; the stated physical scans are read-only otherwise. -/
theorem texActualInitialLaneGuideReadOnlyObserverRowsMaterial {a b k r:Nat}{alpha beta:Type}
    (D:(Fin (k+1) → Bool)≃Fin r) (hg:0<r)
    (lane:Fin k) (negative lastLane:Bool)
    (lo hi nav origin:Fin a → Bool) (recordEnd:Fin b → Bool)
    (Aobs:Fin a → alpha) (Bobs:Fin (TexEpochRecordGuideSize r*b) → beta)
    (raw:∀ x y,stationarySlotOld (texEpochRecordGuidePos hg) x=stationarySlotOld (texEpochRecordGuidePos hg) y → Bobs x=Bobs y) :
    let B:=TexEpochRecordGuideSize r*b
    let held {n:Nat}(T:Table n a B):Prop:=TexActualSelectedPhysicalObserverRowsMaterial T Aobs Bobs
    held (texActualFirstOrderReachMirrorTableMaterial D hg lo) ∧
    held (texActualSelectedFirstOptionalMirrorCleanupTableMaterial D hg lastLane) ∧
    held (signedRulerDriveTable origin .left .stay false) ∧
    held (texActualFirstSignUniformTableMaterial D hg negative lo hi lane) ∧
    held (texActualAdvanceFirstSlotTableMaterial nav) ∧
    held (texActualMirrorToStationaryHighAuthorTableMaterial D hg recordEnd) ∧
    held (texEpochActualMirrorToStationaryLeftTable hg) ∧
    held (texEpochActualBRightSeekTable (fun w=>texEpochLaneGuideRead D hg w (Fin.last k))) ∧
    held (texEpochClearSelectedStationaryGuideTable D hg lane) ∧
    held (texEpochMarkStationaryTrailingTable D hg lane) ∧
    held (texEpochActualStationaryToWindowLowTable D hg) ∧
    held (texActualFirstMovingLaunch10TableMaterial (fun w=>texEpochLaneGuideRead D hg w (Fin.last k)) lo hi nav) ∧
    (∀ mark,held (texEpochActualBRightSeekTable mark)) ∧
    (∀ move n,held (texEpochFixedSignedPairs lo hi move n)) :=by
  intro B held
  have splice {n m:Nat}(X:Table n a B)(Y:Table m a B)(gate:Fin n)(launch:Fin m)(x:held X)(y:held Y):
      held (phaseSpliceTable X Y gate launch):=
    texActualLateBranchSpliceWriteCustodyMaterial X Y gate launch Aobs Bobs x y
  have drive (mark:Fin a→Bool)(ma mb:Motion)(last:Bool):held (signedRulerDriveTable mark ma mb last):=by
    intro q x y
    unfold signedRulerDriveTable
    split
    · split <;> exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  have swap (mark:Fin B→Bool)(ma mb:Motion)(last:Bool):held (rulerSwapTable (signedRulerDriveTable (b:=a) mark ma mb last)):=by
    intro q x y
    unfold rulerSwapTable signedRulerDriveTable
    dsimp only
    split
    · split <;> exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  have pair (b1 b2:Motion)(f1 f2:Bool):held (signedRulerSweepPair lo hi b1 b2 f1 f2):=by
    unfold signedRulerSweepPair
    exact splice _ _ _ _ (drive hi .right b1 f1) (drive lo .left b2 f2)
  have seek (mark:Fin B→Bool):held (taggedSeekTable .b .reverse (fun _ : Fin a=>false) mark):=by
    intro q x y
    unfold taggedSeekTable
    split
    · split <;> exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  have leftOne:held (texEpochActualBLeftOneTable (a:=a) (b:=B)):=drive _ _ _ _
  have leftSeek (mark:Fin B→Bool):held (texEpochActualBLeftSeekTable mark):=swap _ _ _ _
  have rightSeek (mark:Fin B→Bool):held (texEpochActualBRightSeekTable mark):=swap _ _ _ _
  have put (w:Fin B)(j:Fin (k+1))(f:Bool):Bobs (texEpochLaneGuidePut D hg w j f)=Bobs w:=
    raw _ _ (texEpochLaneGuidePutFields D hg w j f).2.2.2
  have reach:held (texActualFirstOrderReachMirrorTableMaterial D hg lo):=by
    unfold texActualFirstOrderReachMirrorTableMaterial
    exact splice _ _ _ _ (drive _ _ _ _) (swap _ _ _ _)
  have cleanup:held (texActualSelectedFirstOptionalMirrorCleanupTableMaterial D hg lastLane):=by
    intro q x y
    unfold texActualSelectedFirstOptionalMirrorCleanupTableMaterial
    split
    · split
      · exact ⟨rfl,raw _ _ (texEpochMirrorHighStampFields D hg y false).2.2.2⟩
      · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  have advance:held (texActualAdvanceFirstSlotTableMaterial nav):=by
    unfold texActualAdvanceFirstSlotTableMaterial
    exact splice _ _ _ _ (drive _ _ _ _) (swap _ _ _ _)
  have signRaw:held (texActualFirstSignRawTableMaterial D hg negative lo hi lane.val):=by
    unfold texActualFirstSignRawTableMaterial
    dsimp only
    apply splice
    · apply splice
      · apply splice
        · apply splice
          · intro q x y
            unfold texOriginalActualRetainedLeaveLocalWLeft
            split <;> exact ⟨rfl,rfl⟩
          · exact seek _
        · intro q x y
          unfold texOriginalActualRetainedEdgeRewindTable
          split <;> exact ⟨rfl,rfl⟩
      · apply splice
        · exact splice _ _ _ _ (pair _ _ _ _) (pair _ _ _ _)
        · intro q x y
          unfold texOriginalSignReserveFixedWalk
          split <;> exact ⟨rfl,rfl⟩
    · intro q x y
      unfold texOriginalActualSignPutRows
      split
      · exact ⟨rfl,rfl⟩
      · exact ⟨rfl,put _ _ _⟩
  have sign:held (texActualFirstSignUniformTableMaterial D hg negative lo hi lane):=by
    intro q x y
    unfold texActualFirstSignUniformTableMaterial texActualFirstSignPadTerminalTableMaterial
    split
    · exact signRaw _ _ _
    · exact ⟨rfl,rfl⟩
  have high:held (texActualMirrorToStationaryHighAuthorTableMaterial D hg recordEnd):=by
    unfold texActualMirrorToStationaryHighAuthorTableMaterial
    apply splice
    · exact splice _ _ _ _ (splice _ _ _ _ leftOne (leftSeek _)) leftOne
    · intro q x y
      unfold texActualStationaryHighAuthorReverseSeekTableMaterial
      split
      · exact ⟨rfl,put _ _ _⟩
      · exact ⟨rfl,rfl⟩
  have back:held (texEpochActualMirrorToStationaryLeftTable hg):=by
    unfold texEpochActualMirrorToStationaryLeftTable
    exact splice _ _ _ _ (splice _ _ _ _ (splice _ _ _ _ leftOne (leftSeek _)) leftOne) (leftSeek _)
  have clear:held (texEpochClearSelectedStationaryGuideTable D hg lane):=by
    intro q x y
    unfold texEpochClearSelectedStationaryGuideTable
    split
    · exact ⟨rfl,put _ _ _⟩
    · exact ⟨rfl,rfl⟩
  have trailingMark:held (texEpochMarkStationaryTrailingTable D hg lane):=by
    intro q x y
    unfold texEpochMarkStationaryTrailingTable
    split
    · exact ⟨rfl,put _ _ _⟩
    · exact ⟨rfl,rfl⟩
  have toW:held (texEpochActualStationaryToWindowLowTable D hg):=by
    unfold texEpochActualStationaryToWindowLowTable
    exact splice _ _ _ _ (rightSeek _) (drive _ _ _ _)
  have launch:held (texActualFirstMovingLaunch10TableMaterial (fun w=>texEpochLaneGuideRead D hg w (Fin.last k)) lo hi nav):=by
    unfold texActualFirstMovingLaunch10TableMaterial
    apply splice
    · apply splice
      · intro q x y
        unfold texActualFirstMovingStationaryHighToWTableMaterial
        split <;> exact ⟨rfl,rfl⟩
      · exact pair _ _ _ _
    · exact advance
  have pairs (move:Motion)(n:Nat):held (texEpochFixedSignedPairs lo hi move n):=by
    induction n with
    | zero=>exact pair _ _ _ _
    | succ n ih=>
      unfold texEpochFixedSignedPairs
      exact splice _ _ _ _ ih (pair _ _ _ _)
  exact ⟨reach,cleanup,drive _ _ _ _,sign,advance,high,back,rightSeek _,clear,trailingMark,toW,launch,rightSeek,pairs⟩

end TwoTapes.Physical.Preparation
