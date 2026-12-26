module
public import SharpSparseBases.AlgorithmMachineWeightedGroupCompact
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedGroup
open scoped BigOperators
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks)
open SharpSparseBases.Algorithm WeightedGreedy GridJobs GridChosenSource
noncomputable section
variable {d R N C:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
def quota (b:Fin d→ℕ) (r A v:ℕ):ℕ:=GridPrep.sampleT b r/(2^v*(32*A*(v+1)^2))

set_option maxHeartbeats 1000000 in
theorem literal_group (rz:∀i,Z i≃Fin (z i))
    (seedValue:∀i,Z i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (remaining:Finset (Fin C))
    (globalN A v:ℕ) (hN:0<N) (costMid:Fin d→ℚ) (costLast:ℚ)
    (Lims:GridCandidateMaster.Limits b z R N (GridPrep.sampleA d))
    (hB:Lims.B=GridPrep.sampleB b remaining.card globalN)
    (hRT:Lims.RT=GridPrep.sampleRT b R remaining.card)
    (hF:dyadicClass (restrictRemaining E remaining) v≠∅) (hT:0<quota b remaining.card A v):
    let order:=fun i=>List.ofFn (rz i).symm
    let r:=remaining.card
    let E':=restrictRemaining E remaining
    let F:=dyadicClass E' v
    let g:=draw Lims rz F (fun i _=>seedValue i)
    let S:=retainedOrdered (siteOrder b N) (siteOrder_complete b N) (List.ofFn id) F g
    let G:=trimGrid S (siteOrder b N) (quota b r A v)
    sampledLengthsTrial order (fun i x=>List.mem_ofFn.mpr ⟨rz i x,by simp⟩) seedValue E globalN A v remaining b hN costMid costLast=
      if (goodRows S (quota b r A v)).Nonempty then
         WeightedAttemptCycle.allChecked E' G hN r (2^v) costMid costLast else []:=by
  intro order r E' F g S G
  let Q:=quota b r A v
  let g0:=gridChoose (fun s:GridSlot b=>order s.1) (slotsOrder b) F fullGridSupport
    (fullGridSeed (fun i _=>seedValue i)) (8*(d+2))
    (((r*(∏i,b i)/(2*ceilRoot (4*(d+2)) globalN):ℕ):ℚ)^(8*(d+2))) ((R:ℚ)*(r*(∏i,b i):ℕ))
  have hg:g=g0:=by
    dsimp only [g,draw,g0]
    rw [hB,hRT]
    simp only [GridPrep.sampleA,GridPrep.sampleB,GridPrep.sampleRT,GridPrep.sampleT,Nat.cast_pow,Nat.cast_mul,r]
    rfl
  let S0:=retainedOrdered (siteOrder b N) (siteOrder_complete b N) (List.ofFn id) F g0
  let G0:=trimGrid S0 (siteOrder b N) Q
  have h0:¬(F=∅ ∨ Q=0):=fun he=>he.elim hF (Nat.ne_of_gt hT)
  have hs:sampledLengthsTrial order (fun i x=>List.mem_ofFn.mpr ⟨rz i x,by simp⟩) seedValue E globalN A v remaining b hN costMid costLast=
      if goodRows S0 Q=∅ then [] else WeightedAttemptCycle.allChecked E' G0 hN r (2^v) costMid costLast:=by
    unfold sampledLengthsTrial
    dsimp only
    change (if F=∅ ∨ Q=0 then [] else if goodRows S0 Q=∅ then [] else _)=_
    rw [ite_eq_right h0]
    rw [WeightedAttemptCycle.checked_trials_exact]
    rfl
  rw [hs]
  change (if goodRows S0 Q=∅ then [] else _)=
    if (goodRows (retainedOrdered (siteOrder b N) (siteOrder_complete b N) (List.ofFn id) F g) Q).Nonempty then
      WeightedAttemptCycle.allChecked E' (trimGrid (retainedOrdered (siteOrder b N) (siteOrder_complete b N) (List.ofFn id) F g) (siteOrder b N) Q) hN r (2^v) costMid costLast else []
  rw [hg]
  change (if goodRows S0 Q=∅ then [] else _)=if (goodRows S0 Q).Nonempty then _ else []
  by_cases h:goodRows S0 Q=∅
  · have hn:¬(goodRows S0 Q).Nonempty:=by rw [h];simp
    rw [ite_eq_left h,ite_eq_right hn]
  · have hn:(goodRows S0 Q).Nonempty:=Finset.ne_empty_iff_nonempty.mp h
    rw [ite_eq_right h,ite_eq_left hn]

set_option maxHeartbeats 1000000 in
theorem encoded_literal (rz:∀i,Z i≃Fin (z i)) (seedValue:∀i,Z i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (remaining:Finset (Fin C))
    (globalN A v:ℕ) (hR:0<R) (hN:0<N) (hC:0<C) (hb:∀i,0<b i)
    (costMid:Fin d→ℚ) (costLast:ℚ)
    (Lims:GridCandidateMaster.Limits b z R N (GridPrep.sampleA d))
    (hB:Lims.B=GridPrep.sampleB b remaining.card globalN)
    (hRT:Lims.RT=GridPrep.sampleRT b R remaining.card)
    (hF:dyadicClass (restrictRemaining E remaining) v≠∅)
    (hT0:0<quota b remaining.card A v) (hmr:2^v≤remaining.card)
    (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀m p,p∈incidence m↔p∈restrictRemaining E remaining m) (W:ℕ)
    (hR':R≤W) (hN':N≤W) (hC':C≤W) (hT:quota b remaining.card A v≤W)
    (hs:∀i,sizes rz (R:=R) (N:=N) i≤W)
    (hU:∀i,LocalGridLookup.rad d R N b i≤W)
    (hw:(Recount.recountWire (rawRequests rz incidence)).length≤W)
    (hr:remaining.card≤W) (acc:List (List Bool)):
    let order:=fun i=>List.ofFn (rz i).symm
    let F:=dyadicClass (restrictRemaining E remaining) v
    let masks:=(sampledLengthsTrial order (fun i x=>List.mem_ofFn.mpr ⟨rz i x,by simp⟩) seedValue E globalN A v remaining b hN costMid costLast).map
      (fun a=>Recount.sourceRow (GreedyBox.canonicalOrder order) a.box)
    ∃ n≤clockP d (GridPrep.sampleA d) Lims.U Lims.w W (d*W),∃ s,
      Ticks (TM2.step (machine d (GridPrep.sampleA d) Lims.ha)) n
        (input (rawGrid Lims rz F incidence (quota b remaining.card A v)) C remaining.card (2^v) (TrialList.queueWire acc))
        ⟨none,none,s⟩ ∧ s (.threshold .out)=TrialList.queueWire (masks.reverse++acc):=by
  intro order F masks
  obtain ⟨n,hn,s,h,hout⟩:=encoded_compact Lims rz (fun i _=>seedValue i) hR hN hC hb
    (restrictRemaining E remaining) incidence hinc F (quota b remaining.card A v) W
    hR' hN' hC' hT hT0 hs hU hw remaining.card (2^v) (by positivity) hmr hr costMid costLast acc
  refine ⟨n,hn,s,h,?_⟩
  unfold masks
  rw [literal_group rz seedValue E remaining globalN A v hN costMid costLast Lims hB hRT hF hT0]
  rw [hout]
  split
  · rfl
  · rfl
end
end SharpSparseBases.Algorithm.Binary.WeightedGroup
