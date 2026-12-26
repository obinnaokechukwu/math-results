module
public import SharpSparseBases.AlgorithmMachineWeightedGroupProvisionLiteral
public import SharpSparseBases.AlgorithmMachineWeightedGroupProvisionUniform
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedGroupProvision
open Turing Turing.TM2to1 StackLinker CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
open SharpSparseBases.Algorithm WeightedGreedy GridChosenSource
noncomputable section
variable {d R N C:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem priceP_mono {d a L P L' P':ℕ} (hL:L≤L') (hP:P≤P'):
    priceP d a L P≤priceP d a L' P':=by
  unfold priceP
  have h:=clearClock_mono (d:=d) (a:=a) hL hP
  gcongr
theorem encoded_literal_one_tape (rz:∀i,Z i≃Fin (z i)) (seedValue:∀i,Z i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (remaining:Finset (Fin C))
    (globalN A v:ℕ) (hR:0<R) (hN:0<N) (hC:0<C) (hb:∀i,0<b i)
    (costMid:Fin d→ℚ) (costLast:ℚ)
    (Lims:GridCandidateMaster.Limits b z R N (GridPrep.sampleA d))
    (hB:Lims.B=GridPrep.sampleB b remaining.card globalN)
    (hRT:Lims.RT=GridPrep.sampleRT b R remaining.card)
    (hF:dyadicClass (restrictRemaining E remaining) v≠∅)
    (hT0:0<WeightedGroup.quota b remaining.card A v)
    (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀m p,p∈incidence m↔p∈restrictRemaining E remaining m) (W:ℕ)
    (hR':R≤W) (hN':N≤W) (hC':C≤W) (hT:WeightedGroup.quota b remaining.card A v≤W)
    (hs:∀i,sizes rz (R:=R) (N:=N) i≤W)
    (hU:∀i,LocalGridLookup.rad d R N b i≤W)
    (hw:(Recount.recountWire (rawRequests rz incidence)).length≤W)
    (hr:remaining.card≤W) (acc:List (List Bool)):
    let order:=fun i=>List.ofFn (rz i).symm
    let F:=dyadicClass (restrictRemaining E remaining) v
    let masks:=(sampledLengthsTrial order (fun i x=>List.mem_ofFn.mpr ⟨rz i x,by simp⟩) seedValue E globalN A v remaining b hN costMid costLast).map
      (fun a=>Recount.sourceRow (GreedyBox.canonicalOrder order) a.box)
    let src:=rawSource Lims rz F incidence (WeightedGroup.quota b remaining.card A v) remaining.card (2^v)
    let q:=TrialList.queueWire acc
    let L:=WeightedGroup.inputP d Lims.U Lims.w W q.length
    let P:=WeightedGroup.clockP d (GridPrep.sampleA d) Lims.U Lims.w W (d*W)
    ∃ tape:TapeCfg Alphabet (Phase d (GridPrep.sampleA d)) (Option Bool),
      ∃ n≤tapeClock L (priceP d (GridPrep.sampleA d) L P),
      TrCfg (⟨none,none,owners src (parked (TrialList.queueWire (masks.reverse++acc)))⟩:Cfg d (GridPrep.sampleA d)) tape ∧
      Ticks (TM1.step (tr (machine d (GridPrep.sampleA d) Lims.ha))) n (packedTape L (input src q)) tape :=by
  intro order F masks src q L P
  obtain ⟨n,hn,h⟩:=encoded_literal rz seedValue E remaining globalN A v hR hN hC hb costMid costLast Lims hB hRT hF hT0 incidence hinc W hR' hN' hC' hT hs hU hw hr acc
  obtain ⟨hm,hmr⟩:=WeightedGroup.positive_mult_from_class E remaining v hF
  have hS:=source_length_bound Lims rz F incidence (WeightedGroup.quota b remaining.card A v) remaining.card (2^v) W q hC' hT hr (hmr.trans hr) hw
  have hQ:q.length≤L:=by
    dsimp [L,WeightedGroup.inputP,WeightedThresholdMaster.inputP]
    omega
  exact ordinary_run Lims.ha _ _ n _ _ h hn (input_bound src q L hS hQ)
theorem encoded_literal_uniform_one_tape (rz:∀i,Z i≃Fin (z i)) (seedValue:∀i,Z i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (remaining:Finset (Fin C))
    (globalN A v:ℕ) (hR:0<R) (hN:0<N) (hC:0<C) (hb:∀i,0<b i)
    (costMid:Fin d→ℚ) (costLast:ℚ)
    (Lims:GridCandidateMaster.Limits b z R N (GridPrep.sampleA d))
    (hB:Lims.B=GridPrep.sampleB b remaining.card globalN)
    (hRT:Lims.RT=GridPrep.sampleRT b R remaining.card)
    (hF:dyadicClass (restrictRemaining E remaining) v≠∅)
    (hT0:0<WeightedGroup.quota b remaining.card A v)
    (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀m p,p∈incidence m↔p∈restrictRemaining E remaining m) (W:ℕ)
    (hR':R≤W) (hN':N≤W) (hC':C≤W) (hT:WeightedGroup.quota b remaining.card A v≤W)
    (hs:∀i,sizes rz (R:=R) (N:=N) i≤W)
    (hU:∀i,LocalGridLookup.rad d R N b i≤W)
    (hw:(Recount.recountWire (rawRequests rz incidence)).length≤W)
    (hr:remaining.card≤W) (acc:List (List Bool)):
    let order:=fun i=>List.ofFn (rz i).symm
    let F:=dyadicClass (restrictRemaining E remaining) v
    let masks:=(sampledLengthsTrial order (fun i x=>List.mem_ofFn.mpr ⟨rz i x,by simp⟩) seedValue E globalN A v remaining b hN costMid costLast).map
      (fun a=>Recount.sourceRow (GreedyBox.canonicalOrder order) a.box)
    let src:=rawSource Lims rz F incidence (WeightedGroup.quota b remaining.card A v) remaining.card (2^v)
    let q:=TrialList.queueWire acc
    let L:=WeightedGroup.inputP d Lims.U Lims.w W 0
    let P:=WeightedGroup.clockP d (GridPrep.sampleA d) Lims.U Lims.w W (d*W)
    ∃ tape:TapeCfg Alphabet (Phase d (GridPrep.sampleA d)) (Option Bool),
      ∃ n≤tapeClock (L+q.length) (priceP d (GridPrep.sampleA d) L P),
      TrCfg (⟨none,none,owners src (parked (TrialList.queueWire (masks.reverse++acc)))⟩:Cfg d (GridPrep.sampleA d)) tape ∧
      Ticks (TM1.step (tr (machine d (GridPrep.sampleA d) Lims.ha))) n (packedTape (L+q.length) (input src q)) tape :=by
  intro order F masks src q L P
  obtain ⟨n,hn,h⟩:=encoded_literal_uniform rz seedValue E remaining globalN A v hR hN hC hb costMid costLast Lims hB hRT hF hT0 incidence hinc W hR' hN' hC' hT hs hU hw hr acc
  obtain ⟨hm,hmr⟩:=WeightedGroup.positive_mult_from_class E remaining v hF
  have hS:=source_length_bound_noqueue Lims rz F incidence (WeightedGroup.quota b remaining.card A v) remaining.card (2^v) W hC' hT hr (hmr.trans hr) hw
  exact ordinary_run Lims.ha _ _ n _ _ h hn (input_bound src q (L+q.length) (fun k=>(hS k).trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _))
end
end SharpSparseBases.Algorithm.Binary.WeightedGroupProvision
