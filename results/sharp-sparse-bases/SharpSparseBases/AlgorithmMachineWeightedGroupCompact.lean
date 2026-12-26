module
public import SharpSparseBases.AlgorithmMachineWeightedGroupTape
public import SharpSparseBases.AlgorithmMachineGridChooseSampleLimits
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedGroup
open Turing Turing.TM2to1 StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
open SharpSparseBases.Algorithm WeightedGreedy GridJobs GridChosenSource
noncomputable section
variable {d a R N C:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
set_option maxHeartbeats 1000000 in
theorem encoded_compact (Lims:GridCandidateMaster.Limits b z R N a) (rz:∀i,Z i≃Fin (z i)) (seed:GridDraw Z b)
    (hR:0<R) (hN:0<N) (hC:0<C) (hb:∀i,0<b i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀m p,p∈incidence m↔p∈E m) (F:Finset (GridCell (Fin R) (Fin N) Z)) (T W:ℕ)
    (hR':R≤W) (hN':N≤W) (hC':C≤W) (hT:T≤W) (hT0:0<T)
    (hs:∀i,sizes rz (R:=R) (N:=N) i≤W)
    (hU:∀i,LocalGridLookup.rad d R N b i≤W)
    (hw:(Recount.recountWire (rawRequests rz incidence)).length≤W)
    (r mult:ℕ) (hmult:0<mult) (hmr:mult≤r) (hr:r≤W)
    (costMid:Fin d→ℚ) (costLast:ℚ) (acc:List (List Bool)):
    let order:=fun i=>List.ofFn (rz i).symm
    let g:=draw Lims rz F seed
    let S:=retainedOrdered (siteOrder b N) (siteOrder_complete b N) (List.ofFn id) F g
    let G:=trimGrid S (siteOrder b N) T
    let masks:=(WeightedAttemptCycle.allChecked E G hN r mult costMid costLast).map
      (fun a=>Recount.sourceRow (GreedyBox.canonicalOrder order) a.box)
    ∃ n≤clockP d a Lims.U Lims.w W (d*W),∃ s:Bank d a→List Bool,
      Ticks (TM2.step (machine d a Lims.ha)) n
        (input (rawGrid Lims rz F incidence T) C r mult (TrialList.queueWire acc)) ⟨none,none,s⟩ ∧
      s (.threshold .out)=TrialList.queueWire (if (goodRows S T).Nonempty then masks.reverse++acc else acc):=by
  intro order g S G masks
  obtain ⟨n,hn,s,h,hout⟩:=encoded_source Lims rz seed hR hN hC hb E incidence hinc F T W hR' hN' hC' hT hT0 hs hU hw r mult hmult hmr hr costMid costLast acc
  have hz:∀i:Fin d,z i≤W:=by
    intro i;have hi:=hs (GridChosenProvision.middleIndex i);rwa [GridChosenProvision.size_rad,rad_middle] at hi
  have hm:=middle_length_bound rz g W hz
  have hclock:=threshold_clock_mono W _ _ hm
  have hp:clockP d a Lims.U Lims.w W (GreedyBox.middleMask order (fun i=>Finset.univ.image (g i))).length≤clockP d a Lims.U Lims.w W (d*W):=by
    unfold clockP
    exact Nat.add_le_add_right (Nat.add_le_add_left hclock _) _
  exact ⟨n,hn.trans hp,s,h,hout⟩
set_option maxHeartbeats 1000000 in
theorem encoded_source_one_tape (Lims:GridCandidateMaster.Limits b z R N a) (rz:∀i,Z i≃Fin (z i)) (seed:GridDraw Z b)
    (hR:0<R) (hN:0<N) (hC:0<C) (hb:∀i,0<b i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀m p,p∈incidence m↔p∈E m) (F:Finset (GridCell (Fin R) (Fin N) Z)) (T W:ℕ)
    (hR':R≤W) (hN':N≤W) (hC':C≤W) (hT:T≤W) (hT0:0<T)
    (hs:∀i,sizes rz (R:=R) (N:=N) i≤W)
    (hU:∀i,LocalGridLookup.rad d R N b i≤W)
    (hw:(Recount.recountWire (rawRequests rz incidence)).length≤W)
    (r mult:ℕ) (hmult:0<mult) (hmr:mult≤r) (hr:r≤W)
    (costMid:Fin d→ℚ) (costLast:ℚ) (acc:List (List Bool)):
    let order:=fun i=>List.ofFn (rz i).symm
    let g:=draw Lims rz F seed
    let S:=retainedOrdered (siteOrder b N) (siteOrder_complete b N) (List.ofFn id) F g
    let G:=trimGrid S (siteOrder b N) T
    let masks:=(WeightedAttemptCycle.allChecked E G hN r mult costMid costLast).map
      (fun a=>Recount.sourceRow (GreedyBox.canonicalOrder order) a.box)
    let x:=input (rawGrid Lims rz F incidence T) C r mult (TrialList.queueWire acc)
    let L:=inputP d Lims.U Lims.w W (TrialList.queueWire acc).length
    ∃ s:Bank d a→List Bool,∃ tape:TapeCfg Alphabet (Phase d a) (Option Bool),
      ∃ n≤SingletonTape.ordinaryClock L (clockP d a Lims.U Lims.w W (d*W)) 6,
        TrCfg ⟨none,none,s⟩ tape∧Ticks (TM1.step (tr (machine d a Lims.ha))) n (packedTape L x) tape ∧
        s (.threshold .out)=TrialList.queueWire (if (goodRows S T).Nonempty then masks.reverse++acc else acc):=by
  intro order g S G masks x L
  obtain ⟨n,hn,s,h,hout⟩:=encoded_compact Lims rz seed hR hN hC hb E incidence hinc F T W hR' hN' hC' hT hT0 hs hU hw r mult hmult hmr hr costMid costLast acc
  have hL:=raw_input_bound Lims rz F incidence T W r mult (TrialList.queueWire acc) hC' hT hr (hmr.trans hr) hw
  obtain ⟨tape,t,ht,hrel,hrun⟩:=ordinary_run Lims.ha x ⟨none,none,s⟩ n L _ h hn hL
  exact ⟨s,tape,t,ht,hrel,hrun,hout⟩
end
end SharpSparseBases.Algorithm.Binary.WeightedGroup
