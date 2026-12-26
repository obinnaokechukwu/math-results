module
public import SharpSparseBases.AlgorithmMachineSampleGroupAttemptComplete
public import SharpSparseBases.AlgorithmMachineGridClockMonotone
public import SharpSparseBases.AlgorithmMachinePivotAttemptWidth
public import SharpSparseBases.AlgorithmMachineWeightedGroupProvisionTape
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleGroupAttempt
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks)
open SharpSparseBases.Algorithm WeightedGreedy GridChosenSource
noncomputable section
def numericP (d W:ℕ):ℕ:=
  GridNumericGuard.budgetP d (GridNumericGuard.uniformV d (4*W+33) (4*W+33) W W) W
def groupP (d W:ℕ):ℕ:=
  WeightedGroupProvision.priceP d (a d) (WeightedGroup.inputP d W W W 0) (WeightedGroup.clockP d (a d) W W W (d*W))
def priceP (d W:ℕ):ℕ:=clearClock d (stageBudget d W (numericP d W) (groupP d W))
theorem group_bound (d U w W:ℕ) (hU:U≤W) (hw:w≤W):
    WeightedGroupProvision.priceP d (a d) (WeightedGroup.inputP d U w W 0) (WeightedGroup.clockP d (a d) U w W (d*W))≤groupP d W:=by
  apply WeightedGroupProvision.priceP_mono
  · unfold WeightedGroup.inputP GridChosenProvision.initialP GridPrep.initialP
    gcongr
  · have h:=GridPrep.price_le_W d (a d) U w W hU hw
    unfold WeightedGroup.clockP GridChosenProvision.clockP
    omega
variable {d R N C:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
set_option maxHeartbeats 1500000 in
theorem encoded_complete_all (Lims:GridCandidateMaster.Limits b z R N (a d)) (rz:∀i,Z i≃Fin (z i)) (seed:∀i,Z i)
    (hR:0<R) (hN:0<N) (hC:0<C)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈inc c↔x∈E c) (remaining:Finset (Fin C)) (hr0:remaining.Nonempty)
    (globalN A v m S W:ℕ)
    (hA:0<A) (hg0:0<globalN) (hm:m≤S) (hrm:remaining.card≤m)
    (hbr:∀i,b i≤remaining.card) (hb:∀i,0<b i)
    (hg:globalN≤m^(2*(d+2))) (hRg:R≤globalN) (hw:GridJobs.gridRawWord d (GridPrep.sampleA d) S≤Lims.w)
    (hw0:0<Lims.w) (hfit:C<2^Lims.w)
    (hrad:∀i,0<LocalGridLookup.rad d R N z i)
    (hradW:∀i,LocalGridLookup.rad d R N z i≤W) (hbW:∀i,LocalGridLookup.rad d R N b i≤W)
    (hRW:R≤W) (hNW:N≤W) (hCW:C≤W) (hrW:remaining.card≤W) (hvW:v≤W) (hwW:Lims.w≤W)
    (hWire:(Recount.recountWire (rawRequests rz inc)).length≤W)
    (hQuota:WeightedGroup.quota b remaining.card A v≤W)
    (hB:Lims.B=GridPrep.sampleB b remaining.card globalN)
    (hRT:Lims.RT=GridPrep.sampleRT b R remaining.card)
    (hAW:A≤W) (hGlobal:globalN≤W) (hLU:Lims.U≤W)
    (costMid:Fin d→ℚ) (costLast:ℚ) (acc:List (List Bool)):
    let D:=sourceData Lims rz inc remaining globalN A v
    let order:=fun i=>List.ofFn (rz i).symm
    let old:=TrialList.queueWire acc
    let masks:=(sampledLengthsTrial order (fun i x=>List.mem_ofFn.mpr ⟨rz i x,by simp⟩) seed E globalN A v remaining b hN costMid costLast).map
      (fun a=>Recount.sourceRow (GreedyBox.canonicalOrder order) a.box)
    ∃ n≤priceP d W,
      Ticks (TM2.step (machine d)) n (input D.src old)
        ⟨none,none,owners D.src (TrialList.queueWire (masks.reverse++acc))⟩ :=by
  intro D order old masks
  have hWire':(Recount.recountWire (rawRequests rz (PivotRestrictRequests.restrictIncidence inc remaining))).length≤W:=
    (PivotAttemptCycle.restricted_wire_le ((List.ofFn (labels rz (R:=R) (N:=N))).flatten) inc remaining).trans hWire
  have hNum:2^v≤remaining.card→GridNumericGuard.price Lims.w globalN R remaining.card A v b
      (GridNumericGuard.scalarU remaining.card A v) (GridNumericGuard.scalarU remaining.card A v)≤numericP d W:=by
    intro hMult
    obtain ⟨hU,hV,hL⟩:=GridNumericGuard.source_caps_bounds remaining.card A v b hbr
    exact (GridNumericGuard.price_uniform Lims.w globalN R remaining.card A v b _ _ (Finset.card_pos.mpr hr0) hU hV hL).trans
      (GridNumericGuard.budget_le_W d remaining.card A v globalN R Lims.w W hrW hAW hvW (hMult.trans hrW) hGlobal hRW hwW)
  have hGroup:=group_bound d Lims.U Lims.w W hLU hwW
  exact encoded_complete Lims rz seed hR hN hC E inc hinc remaining hr0
    globalN A v m S W (numericP d W) (groupP d W) hA hg0 hm hrm hbr hb hg hRg hw hw0 hfit hrad hradW hbW hRW hNW hCW hrW hvW hwW
    hWire hWire' hQuota hB hRT hNum hGroup costMid costLast acc
end
end SharpSparseBases.Algorithm.Binary.SampleGroupAttempt
