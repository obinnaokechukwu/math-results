module
public import SharpSparseBases.AlgorithmMachineWeightedGroupProvisionQueueBound
public import SharpSparseBases.AlgorithmMachineWeightedGroupProvisionExcept
import Mathlib.Tactic
/-! Uniform actual group execution and retirement for arbitrary prior queue.
The physical keep owner is not scanned or charged for a nonexistent
copy. All other banks have literal source-length bounds. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedGroupProvision
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join)
open SharpSparseBases.Algorithm WeightedGreedy GridChosenSource
noncomputable section
variable {d a R N C:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
set_option maxHeartbeats 1000000 in
theorem encoded_source_uniform (Lims:GridCandidateMaster.Limits b z R N a) (rz:∀i,Z i≃Fin (z i)) (seed:GridDraw Z b)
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
    let g:=WeightedGroup.draw Lims rz F seed
    let S:=retainedOrdered (siteOrder b N) (siteOrder_complete b N) (List.ofFn id) F g
    let G:=trimGrid S (siteOrder b N) T
    let masks:=(WeightedAttemptCycle.allChecked E G hN r mult costMid costLast).map
      (fun a=>Recount.sourceRow (GreedyBox.canonicalOrder order) a.box)
    let src:=rawSource Lims rz F incidence T r mult
    let q:=TrialList.queueWire acc
    let L:=WeightedGroup.inputP d Lims.U Lims.w W 0
    let P:=WeightedGroup.clockP d a Lims.U Lims.w W (d*W)
    ∃ n≤priceP d a L P,Ticks (TM2.step (machine d a Lims.ha)) n (input src q)
      ⟨none,none,owners src (parked (TrialList.queueWire (if (goodRows S T).Nonempty then masks.reverse++acc else acc)))⟩:=by
  intro order g S G masks src q L P
  obtain ⟨n,hn,s,h,hout⟩:=WeightedGroup.encoded_compact Lims rz seed hR hN hC hb E incidence hinc F T W
    hR' hN' hC' hT hT0 hs hU hw r mult hmult hmr hr costMid costLast acc
  have hB:=raw_input_except Lims rz F incidence T r mult W q hC' hT hr (hmr.trans hr) hw
  have hSrc:=source_length_bound_noqueue Lims rz F incidence T r mult W hC' hT hr (hmr.trans hr) hw
  have hCopy:=copy_run Lims.ha src q
  obtain ⟨hL,hK,hT',hp,hc⟩:=seed_empty (a:=a) src q
  have hSeed:=seed_run Lims.ha src (copied src (parked q)) hL hK hT' hp hc
  rw [source_ready Lims rz F incidence T r mult q] at hSeed
  obtain ⟨t,ht,hRun⟩:=run_clear_except Lims.ha src (start d a) _ s none none n L h hB
  change s queue=_ at hout
  rw [hout] at hRun
  have hCp:=copy_price_bound src L hSrc
  have hCl:=clearClock_mono (d:=d) (a:=a) (L:=L) (L':=L) le_rfl hn
  change t≤clearClock d a L n at ht
  change n≤P at hn
  change clearClock d a L n≤clearClock d a L P at hCl
  refine ⟨copiedPrice src+1+t,?_,ticks_join (ticks_join hCopy hSeed) hRun⟩
  unfold priceP;omega


set_option maxHeartbeats 1000000 in
theorem encoded_literal_uniform (rz:∀i,Z i≃Fin (z i)) (seedValue:∀i,Z i)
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
    ∃ n≤priceP d (GridPrep.sampleA d) L P,Ticks (TM2.step (machine d (GridPrep.sampleA d) Lims.ha)) n
      (input src q) ⟨none,none,owners src (parked (TrialList.queueWire (masks.reverse++acc)))⟩:=by
  intro order F masks src q L P
  obtain ⟨hm,hmr⟩:=WeightedGroup.positive_mult_from_class E remaining v hF
  obtain ⟨n,hn,h⟩:=encoded_source_uniform Lims rz (fun i _=>seedValue i) hR hN hC hb
    (restrictRemaining E remaining) incidence hinc F (WeightedGroup.quota b remaining.card A v) W hR' hN' hC' hT hT0 hs hU hw
    remaining.card (2^v) hm hmr hr costMid costLast acc
  refine ⟨n,hn,?_⟩
  unfold masks
  rw [WeightedGroup.literal_group rz seedValue E remaining globalN A v hN costMid costLast Lims hB hRT hF hT0]
  convert h using 4
  split <;> rfl
end
end SharpSparseBases.Algorithm.Binary.WeightedGroupProvision
