module
public import WindowTexActualSelectedFirstCueBoundariesAndSlicesMaterial
public import WindowTexActualSelectedFirstCueMeasuredDatumMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Extract only a small concrete witness datum from the real measured
existential, with the untouched physical proof tail. Existential
selection is from the same actual witness, with no alternative run.
There is no large packet motive or nested dependent generalize. -/
theorem texActualSelectedFirstCueMeasuredDatumOfWitnessMaterialAndSlices
    {q a b p h g k blocks K movingCopy movingFit movingShift movingWrite allLanes opening closing : Nat}{OA:Type}
    (hg : 0<h) (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (mirrorCodec : (Fin (k+1) → Bool)≃Fin h)
    (enc : Fin p≃(Fin k → Fin g×Bool)) (kPos : 0<k) (Kroom : 8≤K)
    (allLanesShape : allLanes=k*(315+2*k)+10) (blocksRoom : 10≤blocks)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (s epochStart row price : Nat) (positive : 0<s)
    (A1 Bparent : Int) (logical : TexActualVirtualRecordMaterial k g)
    (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB : Int → Prop)
    (permanentA:Option (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))→OA) :
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexSelectedAllocatorFullA p a
    let D:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    ∀ (c : Configuration Q A D) (blank : Fin g)
      (S : Table Q A D)
      (P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl Q (10*D^5+1) 1 k g)
        (TexTwoTapeOriginalWord A D) (Fin g)),
    TexActualSelectedFirstCueMeasuredWitnessMaterialAndSlices (q:=q) (blocks:=blocks) (K:=K) (movingCopy:=movingCopy) (movingFit:=movingFit) (movingShift:=movingShift) (movingWrite:=movingWrite)
      (allLanes:=allLanes) (opening:=opening) (closing:=closing)
      hg ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hs hinner mirrorCodec enc kPos Kroom allLanesShape blocksRoom
      source coins s epochStart row price positive A1 Bparent logical ordinal coin cursor latch ownsA ownsB writesA writesB permanentA c blank S P →
    ∃ datum : TexActualFirstCueMeasuredDatumMaterial Q A D k g,
      TexActualSelectedFirstCueMeasuredTailMaterialAndSlices (q:=q) (blocks:=blocks) (K:=K) (movingCopy:=movingCopy) (movingFit:=movingFit) (movingShift:=movingShift) (movingWrite:=movingWrite)
      (allLanes:=allLanes) (opening:=opening) (closing:=closing)
      hg ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hs hinner mirrorCodec enc kPos Kroom allLanesShape blocksRoom
      source coins s epochStart row price positive A1 Bparent logical ordinal coin cursor latch ownsA ownsB writesA writesB permanentA c blank S P datum :=by
  intro ingress W E A D Q c blank S P measured
  unfold TexActualSelectedFirstCueMeasuredWitnessMaterialAndSlices at measured
  refine Exists.elim measured ?_
  intro firstPaid firstFields
  refine Exists.elim firstFields.2.2 ?_
  intro allocPaid allocFields
  refine Exists.elim allocFields.2.2 ?_
  intro paid finishSource
  refine Exists.elim finishSource ?_
  intro finish virtSource
  refine Exists.elim virtSource ?_
  intro virt ordSource
  refine Exists.elim ordSource ?_
  intro ord coSource
  refine Exists.elim coSource ?_
  intro co curSource
  refine Exists.elim curSource ?_
  intro cur latSource
  refine Exists.elim latSource ?_
  intro lat rowsSource
  refine Exists.elim rowsSource ?_
  intro rows logicalSource
  refine Exists.elim logicalSource ?_
  intro logicalOut treeSource
  refine Exists.elim treeSource ?_
  intro tree fields
  let datum:TexActualFirstCueMeasuredDatumMaterial Q A D k g:={
    firstPaid:=firstPaid, allocPaid:=allocPaid, paid:=paid, finish:=finish, virt:=virt,
    ord:=ord, co:=co, cur:=cur, lat:=lat, rows:=rows, logicalOut:=logicalOut, tree:=tree}
  exact ⟨datum,fields⟩

end TwoTapes.Physical.Preparation
