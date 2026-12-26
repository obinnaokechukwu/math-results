module
public import SharpSparseBases.AlgorithmMachineWeightedGroupProvisionSource
public import SharpSparseBases.AlgorithmMachineWeightedGroupSkip
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedGroupProvision
open Turing Turing.TM2to1 StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
open SharpSparseBases.Algorithm WeightedGreedy GridChosenSource
noncomputable section
variable {d R N C:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]

set_option maxHeartbeats 1000000 in
theorem encoded_literal (rz:∀i,Z i≃Fin (z i)) (seedValue:∀i,Z i)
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
    ∃ n≤priceP d (GridPrep.sampleA d) L P,Ticks (TM2.step (machine d (GridPrep.sampleA d) Lims.ha)) n
      (input src q) ⟨none,none,owners src (parked (TrialList.queueWire (masks.reverse++acc)))⟩:=by
  intro order F masks src q L P
  obtain ⟨hm,hmr⟩:=WeightedGroup.positive_mult_from_class E remaining v hF
  obtain ⟨n,hn,h⟩:=encoded_source Lims rz (fun i _=>seedValue i) hR hN hC hb
    (restrictRemaining E remaining) incidence hinc F (WeightedGroup.quota b remaining.card A v) W hR' hN' hC' hT hT0 hs hU hw
    remaining.card (2^v) hm hmr hr costMid costLast acc
  refine ⟨n,hn,?_⟩
  unfold masks
  rw [WeightedGroup.literal_group rz seedValue E remaining globalN A v hN costMid costLast Lims hB hRT hF hT0]
  convert h using 4
  split <;> rfl
end
end SharpSparseBases.Algorithm.Binary.WeightedGroupProvision
