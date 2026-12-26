module
public import WindowTexActualSelectedAllLanePhysicalTableMaterial
public import WindowTexActualLateBranchNineteenAllPrefixCustodyMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- A literal physical row preserves these two independently
selected observers at the scanned cells. -/
def TexActualSelectedPhysicalObserverRowsMaterial {q a b:Nat}{alpha beta:Type}
    (T:Table q a b) (Aobs:Fin a → alpha) (Bobs:Fin b → beta) : Prop :=
  ∀ q x y,Aobs (T q x y).writeA=Aobs x ∧ Bobs (T q x y).writeB=Bobs y

theorem texActualEitherTerminalObserverRowsMaterial {n m a b:Nat}{alpha beta:Type}
    (old:Table n a b) (next:Table m a b) (g0 g1:Fin n) (launch:Fin m)
    (Aobs:Fin a → alpha) (Bobs:Fin b → beta)
    (one:TexActualSelectedPhysicalObserverRowsMaterial old Aobs Bobs)
    (two:TexActualSelectedPhysicalObserverRowsMaterial next Aobs Bobs) :
    TexActualSelectedPhysicalObserverRowsMaterial (texActualEitherTerminalSpliceMaterial old next g0 g1 launch) Aobs Bobs :=by
  intro q x y
  unfold texActualEitherTerminalSpliceMaterial
  split
  · dsimp only
    split
    · exact two _ _ _
    · exact one _ _ _
  · exact two _ _ _

theorem texActualFixedLanePrefixObserverRowsMaterial {k q a b:Nat}{alpha beta:Type}
    (banks:Fin k → Table q a b) (g0 g1 launch:Fin q)
    (Aobs:Fin a → alpha) (Bobs:Fin b → beta)
    (rows:∀ i,TexActualSelectedPhysicalObserverRowsMaterial (banks i) Aobs Bobs)
    (n:Nat) (hn:n<k) :
    TexActualSelectedPhysicalObserverRowsMaterial (texActualFixedLanePrefixTableMaterial banks g0 g1 launch n hn) Aobs Bobs :=by
  induction n with
  | zero =>
    intro j x y
    unfold texActualFixedLanePrefixTableMaterial
    exact rows ⟨0,hn⟩ _ _ _
  | succ n ih =>
    unfold texActualFixedLanePrefixTableMaterial
    exact texActualEitherTerminalObserverRowsMaterial _ _ _ _ _ Aobs Bobs (ih (by omega)) (rows ⟨n+1,hn⟩)

/-- Physical observer proofs of the eleven exact current signed
components and read-only back8 compose through their original
literal fixed splice, including every producing row. -/
theorem texActualDistinctHighLaneSuffixObserverRowsMaterial {k a b:Nat}{alpha beta:Type}
    (C:TexActualR6LaneSuffixComponentsMaterial k a b) (back:Table 8 a b)
    (Aobs:Fin a → alpha) (Bobs:Fin b → beta)
    (reach:TexActualSelectedPhysicalObserverRowsMaterial C.reach Aobs Bobs)
    (reflect:TexActualSelectedPhysicalObserverRowsMaterial C.reflect Aobs Bobs)
    (broadcast:TexActualSelectedPhysicalObserverRowsMaterial C.broadcast Aobs Bobs)
    (cleanup:TexActualSelectedPhysicalObserverRowsMaterial C.cleanup Aobs Bobs)
    (rewind:TexActualSelectedPhysicalObserverRowsMaterial C.rewind Aobs Bobs)
    (sign:TexActualSelectedPhysicalObserverRowsMaterial C.sign Aobs Bobs)
    (advance:TexActualSelectedPhysicalObserverRowsMaterial C.advance Aobs Bobs)
    (high:TexActualSelectedPhysicalObserverRowsMaterial C.toStationary Aobs Bobs)
    (incoming:TexActualSelectedPhysicalObserverRowsMaterial C.incoming Aobs Bobs)
    (clear:TexActualSelectedPhysicalObserverRowsMaterial C.clear Aobs Bobs)
    (stage:TexActualSelectedPhysicalObserverRowsMaterial C.stage Aobs Bobs)
    (backRows:TexActualSelectedPhysicalObserverRowsMaterial back Aobs Bobs) :
    TexActualSelectedPhysicalObserverRowsMaterial (texActualSelectedDistinctHighLaneSuffixTableMaterial C back) Aobs Bobs :=by
  have splice {n m:Nat}(X:Table n a b)(Y:Table m a b)(gate:Fin n)(launch:Fin m)
      (x:TexActualSelectedPhysicalObserverRowsMaterial X Aobs Bobs)
      (y:TexActualSelectedPhysicalObserverRowsMaterial Y Aobs Bobs):
      TexActualSelectedPhysicalObserverRowsMaterial (phaseSpliceTable X Y gate launch) Aobs Bobs:=
    texActualLateBranchSpliceWriteCustodyMaterial X Y gate launch Aobs Bobs x y
  unfold texActualSelectedDistinctHighLaneSuffixTableMaterial
  exact splice _ _ _ _
    (splice _ _ _ _
      (splice _ _ _ _ reach (splice _ _ _ _ reflect broadcast))
      (splice _ _ _ _ (splice _ _ _ _ cleanup rewind) (splice _ _ _ _ (splice _ _ _ _ sign high) advance)))
    (splice _ _ _ _ incoming (splice _ _ _ _ (splice _ _ _ _ clear stage) backRows))

/-- All logical lanes in the actually selected enlarged physical
bank: each actual lane's two literal sign branches share the same
selected original fields. No measurement or future run is assumed. -/
theorem texActualDistinctHighSignedLaneObserverRowsMaterial {k a b:Nat}{alpha beta:Type}
    (order:Table 13 a b) (forward backward:TexActualR6LaneSuffixComponentsMaterial k a b) (back:Table 8 a b)
    (Aobs:Fin a → alpha) (Bobs:Fin b → beta)
    (compare:TexActualSelectedPhysicalObserverRowsMaterial order Aobs Bobs)
    (pos:TexActualSelectedPhysicalObserverRowsMaterial (texActualSelectedDistinctHighLaneSuffixTableMaterial forward back) Aobs Bobs)
    (neg:TexActualSelectedPhysicalObserverRowsMaterial (texActualSelectedDistinctHighLaneSuffixTableMaterial backward back) Aobs Bobs) :
    TexActualSelectedPhysicalObserverRowsMaterial (texActualSelectedDistinctHighSignedLaneTableMaterial order forward backward back) Aobs Bobs :=by
  unfold texActualSelectedDistinctHighSignedLaneTableMaterial
  exact texActualLateBranchSpliceWriteCustodyMaterial _ _ _ _ Aobs Bobs
    (texActualEitherTerminalObserverRowsMaterial _ _ _ _ _ Aobs Bobs compare pos) neg

theorem texActualSelectedAllLanePhysicalObserverFoldMaterial {p a b k g r:Nat}{alpha beta:Type}
    (hk:0<k) (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (G:(Fin (k+1) → Bool)≃Fin r) (hg:0<r)
    (E:Fin p≃TexOriginalLogicalRecord k g) (filler:Fin g)
    (Aobs:Fin (TexActualSuccessShiftA p a) → alpha)
    (Bobs:Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b) → beta) :
    let order:=texActualSelectedAllLaneOrderMaterial G hg hp ha hA hd hh hr E
    let comps:=fun (lane:Fin k) negative=>texActualSelectedAllLaneComponentsMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E lane filler negative
    let back:=texEpochActualMirrorToStationaryLeftTable (a:=TexActualSuccessShiftA p a) (b:=TexFixedArithFullB p b) hg
    let dHigh:=fun w=>texEpochLaneGuideRead G hg w (Fin.last k)
    let lo:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
    let hi:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
    let nav:=fun w=>rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    (∀ lane,TexActualSelectedPhysicalObserverRowsMaterial (order lane) Aobs Bobs) →
    (∀ lane neg,TexActualSelectedPhysicalObserverRowsMaterial (texActualSelectedDistinctHighLaneSuffixTableMaterial (comps lane neg) back) Aobs Bobs) →
    TexActualSelectedPhysicalObserverRowsMaterial (texActualFirstMovingLaunch10TableMaterial dHigh lo hi nav) Aobs Bobs →
    TexActualSelectedPhysicalObserverRowsMaterial
      (texActualSelectedAllLanePhysicalTableMaterial hk h0 hN hw ha hA hp hb hB hd hh hr G hg E filler) Aobs Bobs :=by
  intro order comps back dHigh lo hi nav compare suffix launch
  have banks (i:Fin k):TexActualSelectedPhysicalObserverRowsMaterial
      (texActualSelectedDistinctHighSignedLaneTableMaterial (order i) (comps i false) (comps i true) back) Aobs Bobs:=
    texActualDistinctHighSignedLaneObserverRowsMaterial _ _ _ _ Aobs Bobs (compare i) (suffix i false) (suffix i true)
  have prefixRows:=texActualFixedLanePrefixObserverRowsMaterial
    (fun j=>texActualSelectedDistinctHighSignedLaneTableMaterial (order j) (comps j false) (comps j true) back)
    (texActualR6LaneForwardStopMaterial k) (texActualR6LaneNegativeStopMaterial k) (texActualR6LaneEntryMaterial k) Aobs Bobs banks (k-1) (by omega)
  unfold texActualSelectedAllLanePhysicalTableMaterial texActualSelectedDistinctHighAllLanePrefixTableMaterial
  exact texActualEitherTerminalObserverRowsMaterial _ _ _ _ _ Aobs Bobs prefixRows launch

end TwoTapes.Physical.Preparation
