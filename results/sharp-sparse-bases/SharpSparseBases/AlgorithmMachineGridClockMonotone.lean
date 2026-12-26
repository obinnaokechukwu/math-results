module
public import SharpSparseBases.AlgorithmMachineGridNumericAutoClock
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridPrep
def Mono2 (f:ℕ→ℕ→ℕ):Prop:=∀ U w V W, U≤V→w≤W→f U w≤f V W
theorem mono_const (C:ℕ):Mono2 (fun _ _=>C):=by intro U w V W _ _;exact le_rfl
theorem mono_U:Mono2 (fun U _=>U):=by intro U w V W h _;exact h
theorem mono_w:Mono2 (fun _ w=>w):=by intro U w V W _ h;exact h
theorem mono_add {f g:ℕ→ℕ→ℕ} (hf:Mono2 f) (hg:Mono2 g):Mono2 (fun U w=>f U w+g U w):=by
  intro U w V W hU hw;exact Nat.add_le_add (hf _ _ _ _ hU hw) (hg _ _ _ _ hU hw)
theorem mono_mul {f g:ℕ→ℕ→ℕ} (hf:Mono2 f) (hg:Mono2 g):Mono2 (fun U w=>f U w*g U w):=by
  intro U w V W hU hw;exact Nat.mul_le_mul (hf _ _ _ _ hU hw) (hg _ _ _ _ hU hw)
theorem mono_pow {f:ℕ→ℕ→ℕ} (hf:Mono2 f) (n:ℕ):Mono2 (fun U w=>(f U w)^n):=by
  intro U w V W hU hw;exact Nat.pow_le_pow_left (hf _ _ _ _ hU hw) _
theorem site_mono (K:ℕ):Mono2 (fun U _=>LocalRoutedAtom.siteBound K U):=by
  unfold LocalRoutedAtom.siteBound
  exact (mono_add (mono_add (mono_mul (mono_const (K)) (mono_add (mono_add (mono_mul (mono_pow (mono_add mono_U (mono_const 1)) (K)) (mono_add (mono_mul (mono_const 2) mono_U) (mono_const 3))) (mono_mul (mono_const 2) mono_U)) (mono_const 5))) (mono_mul (mono_const 2) (mono_pow mono_U (K)))) (mono_const 12))
theorem routed_mono (J K:ℕ):Mono2 (fun U _=>LocalRoutedAtom.clockBound J K U):=by
  unfold LocalRoutedAtom.clockBound
  exact (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_mul (mono_const (J*K)) (mono_add (mono_mul (mono_const 2) mono_U) (mono_const 4))) (mono_const 1)) (mono_mul (mono_const (J)) (site_mono K))) (mono_const 1)) (mono_mul (mono_const (J*K)) (mono_add mono_U (mono_const 1)))) (mono_const 1)) (mono_const 1))
theorem step_mono (L P J K:ℕ):Mono2 (fun U _=>GridOccurrenceLoop.stepBound L P J K U):=by
  unfold GridOccurrenceLoop.stepBound
  exact (mono_add (mono_add (mono_add (routed_mono J K) (mono_mul (mono_const (P)) (mono_add (mono_mul (mono_const 8) mono_U) (mono_const 12)))) (mono_mul (mono_const (L)) (mono_add mono_U (mono_const 2)))) (mono_const 5))
theorem cycle_mono (d a J P M:ℕ):Mono2 (fun U w=>GridJobIteration.cycleP d a J P M U (GridJobIteration.frameP d U w) w):=by
  unfold GridJobIteration.cycleP GridJobIteration.frameP GridJobIteration.initOneP GridOnlineStep.price
  exact (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_mul (mono_const (J*GridDynamicOwners.K d)) (mono_add (mono_mul (mono_const 2) mono_U) (mono_const 4))) (mono_const 1)) (mono_mul (mono_const (J*d)) (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_mul mono_U (mono_add mono_U (mono_const 3))) (mono_add mono_U (mono_const 3))) (mono_add (mono_add (mono_mul mono_U (mono_add mono_U (mono_const 2))) (mono_add mono_U (mono_const 2))) (mono_const 1))) mono_U) (mono_const 2)) (mono_mul (mono_const 2) mono_U)) (mono_const 8)))) (mono_const (2*(J*d)))) (mono_const 5)) (mono_mul (mono_pow mono_U (J*d)) (step_mono (J*d) P J (d+2)))) (mono_mul (mono_mul (mono_const 2) (mono_pow mono_U (2*(a+1)*d))) (mono_add (mono_mul (mono_const 2) mono_w) (mono_const 3)))) (mono_const 7)) (mono_mul (mono_const 40) (mono_pow mono_w (2)))) (mono_mul (mono_const 58) mono_w)) (mono_const 37)) (mono_add (mono_add (mono_mul (mono_const 80) (mono_pow mono_w (2))) (mono_mul (mono_const 116) mono_w)) (mono_const 73))) (mono_mul (mono_const 2) mono_w)) (mono_const 5)) (mono_mul (mono_const (Fintype.card (GridDynamicOwners.RouteBank d J M))) (mono_add (mono_add (mono_add (mono_add (mono_add mono_w (mono_pow mono_U (d+2))) (mono_mul mono_U (mono_add mono_U (mono_const 2)))) (mono_const 1)) mono_U) (mono_const 1)))) (mono_mul (mono_const 4) mono_w)) (mono_const 8)) (mono_mul (mono_const (M)) (mono_add mono_U (mono_const 2)))) (mono_const 2))
theorem raw_stage_mono (d a:ℕ):Mono2 (GridSourceMaster.rawStageP d a):=by
  unfold GridSourceMaster.rawStageP
  exact (mono_add (mono_mul (mono_pow mono_U (1+1*(d+1))) (cycle_mono d a 1 (GridSourceMaster.pairCard 1 d) (1+1*(d+1)))) (mono_const 1))
theorem within_stage_mono (d a:ℕ):Mono2 (GridSourceMaster.withinStageP d a):=by
  unfold GridSourceMaster.withinStageP
  exact (mono_add (mono_mul (mono_pow mono_U (1+2*(d+1))) (mono_add (mono_add (mono_add (cycle_mono d a 2 (GridSourceMaster.pairCard 2 d) (1+2*(d+1))) (mono_mul (mono_const (d)) (mono_add (mono_mul (mono_const 8) mono_U) (mono_const 12)))) (mono_mul (mono_const 4) mono_U)) (mono_const 10))) (mono_const 1))
theorem cross_stage_mono (d a:ℕ):Mono2 (GridSourceMaster.crossStageP d a):=by
  unfold GridSourceMaster.crossStageP
  exact (mono_add (mono_mul (mono_pow mono_U (2+a*(d+(d+1)))) (mono_add (mono_add (mono_add (mono_add (cycle_mono d a (a*2) (GridSourceMaster.pairCard (a*2) d) (2+a*(d+(d+1)))) (mono_mul (mono_const (Fintype.card (GridJobs.allDistinctPair (a*2)))) (mono_add (mono_mul (mono_const 4) mono_U) (mono_const 5)))) (mono_mul (mono_const 4) mono_U)) (mono_mul (mono_const 2) mono_w)) (mono_const 13))) (mono_const 1))
theorem restored_mono (d a:ℕ):Mono2 (GridSourceMaster.restoredClockP d a):=by
  unfold GridSourceMaster.restoredClockP GridSourceMaster.stageP
  exact (mono_mul (mono_const (d+2)) (mono_add (mono_mul (mono_add (mono_add (mono_pow mono_U (1+1*(d+1))) (mono_pow mono_U (1+2*(d+1)))) (mono_pow mono_U (2+a*(d+(d+1))))) (mono_add (mono_add (raw_stage_mono d a) (within_stage_mono d a)) (cross_stage_mono d a))) (mono_const 1)))
theorem candidate_mono (d a:ℕ):Mono2 (GridCandidateMaster.candidateP d a):=by
  unfold GridCandidateMaster.candidateP GridCandidateMaster.replaceP
  exact (mono_add (mono_add (mono_add (mono_add (mono_add (mono_mul (mono_const 2) mono_U) (mono_const 9)) (mono_add (mono_add (mono_add (mono_mul mono_U (mono_add mono_U (mono_const 3))) (mono_mul mono_U (mono_add mono_U (mono_const 2)))) (mono_mul (mono_const 3) mono_U)) (mono_const 8))) (mono_add (restored_mono d a) (mono_const 1))) (mono_add (mono_add (mono_mul (mono_const 42) mono_w) (mono_mul (mono_const 3) mono_U)) (mono_const 58))) (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_mul mono_U (mono_add mono_U (mono_const 3))) (mono_mul mono_U (mono_add mono_U (mono_const 2)))) (mono_mul (mono_const 3) mono_U)) (mono_const 8)) (mono_mul (mono_const (Fintype.card GridLedgerReset.Bank)) (mono_add mono_w (mono_const 1)))) (mono_mul (mono_const 6) mono_w)) (mono_const 12)))
theorem price_mono (d a:ℕ):Mono2 (price d a):=by
  unfold price GridSlotsLoop.gridClockP GridSlotsLoop.slotsP GridSlotsLoop.axisP GridRankLoop.slotP
    GridRankLoop.scanP GridCandidateMaster.replaceP
  exact (mono_add (mono_add (mono_add (mono_mul (mono_const (Ncmd d a)) (mono_add (mono_mul (mono_const 2) (mono_add mono_U mono_w)) (mono_const 5))) (mono_const 1)) (mono_add (mono_add (mono_mul (mono_const (d)) (mono_add (mono_add (mono_mul (mono_const 3) mono_U) (mono_const 5)) (mono_mul mono_U (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_mul (mono_const 2) mono_U) (mono_const 4)) (mono_mul mono_U (mono_add (candidate_mono d a) (mono_const 1)))) (mono_mul (mono_const 2) mono_U)) (mono_const 9)) (mono_add (mono_add (mono_add (mono_mul mono_U (mono_add mono_U (mono_const 3))) (mono_mul mono_U (mono_add mono_U (mono_const 2)))) (mono_mul (mono_const 3) mono_U)) (mono_const 8))) (mono_mul (mono_const (Fintype.card GridRankLoop.Clean)) (mono_add (mono_add mono_U mono_w) (mono_const 1)))) (mono_const 2)) (mono_const 1))))) (mono_mul (mono_const (d)) (mono_add (mono_mul (mono_const 2) (mono_add (mono_mul mono_U (mono_add mono_U (mono_const 2))) (mono_const 1))) (mono_const 3)))) (mono_const 2))) (mono_const 1))
theorem price_le_W (d a U w W:ℕ) (hU:U≤W) (hw:w≤W):price d a U w≤price d a W W:=
  price_mono d a U w W W hU hw
end SharpSparseBases.Algorithm.Binary.GridPrep
namespace SharpSparseBases.Algorithm.Binary.GridBMachine
open GridPrep
theorem power_clock_mono2 (k:ℕ):Mono2 (fun _ w=>FixedPower.clock w k):=by
  unfold FixedPower.clock FixedPower.roundClock
  exact mono_add (mono_add (mono_mul (mono_const k) (mono_add (mono_add (mono_mul (mono_const 20) (mono_pow mono_w 2)) (mono_mul (mono_const 18) mono_w)) (mono_const 7))) (mono_mul (mono_const 2) mono_w)) (mono_const 4)
theorem root_scan_mono2 (k:ℕ):Mono2 (fun _ w=>GridRootMachine.scanPrice k w):=by
  unfold GridRootMachine.scanPrice GridRootMachine.trialPrice
  exact mono_add (mono_add (mono_add (mono_add (power_clock_mono2 k) (mono_mul (mono_const 9) mono_w)) (mono_const 20)) (mono_mul (mono_const 2) mono_w)) (mono_const 5)
theorem price_mono2 (k a:ℕ):Mono2 (fun U w=>price k a w U U):=by
  unfold price
  exact (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_mul (mono_const 2) mono_w) (mono_const 5)) (mono_mul mono_U (root_scan_mono2 k))) (mono_const 1)) (mono_const 1)) (mono_add mono_w (mono_const 3))) (mono_mul (mono_add mono_w (mono_const 1)) (mono_add (mono_mul (mono_const 6) mono_U) (mono_const 4)))) (mono_const 2)) (mono_add (mono_mul (mono_const 2) mono_U) (mono_const 5))) (mono_mul (mono_add mono_U (mono_const 1)) (mono_add (mono_mul (mono_const 6) mono_U) (mono_const 5)))) (mono_const 1)) (mono_add (mono_mul (mono_const 2) mono_w) (mono_const 5))) (mono_mul mono_U (mono_add (mono_mul (mono_const 2) mono_w) (mono_const 3)))) (mono_const 2)) (mono_add (mono_mul (mono_const 2) mono_w) (mono_const 5))) (mono_const 1)) (power_clock_mono2 a)) (mono_const 1))
end SharpSparseBases.Algorithm.Binary.GridBMachine
namespace SharpSparseBases.Algorithm.Binary.GridNumericGuard
open GridPrep
theorem rt_mono:Mono2 (fun V w=>GridRT.price w V V):=by
  intro U w V W hU hw;exact GridRT.price_mono hw hU hU
theorem budget_mono (d:ℕ):Mono2 (budgetP d):=by
  unfold budgetP CapacityUnary.stageClock
  exact (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_add (mono_const 33) (mono_add (mono_mul (mono_const (Fintype.card (SampleT0Caps.Key d))) (mono_add (mono_mul (mono_const 2) mono_U) (mono_const 4))) (mono_const 2))) (mono_mul (mono_const (Fintype.card (SampleT0Caps.Key d))) (mono_add mono_U (mono_const 3)))) (mono_mul mono_U (mono_add (mono_mul (mono_const (d+1)) (mono_add mono_U (mono_const 2))) (mono_const 3)))) (mono_const 1)) (mono_add (mono_mul (mono_const 3) mono_U) (mono_const 4))) (mono_mul mono_U (mono_add (mono_mul (mono_const 5) (mono_add mono_U (mono_const 2))) (mono_const 3)))) (mono_const 1)) (mono_mul (mono_add mono_U (mono_const 1)) (mono_add (mono_mul (mono_const 3) mono_U) (mono_const 5)))) (mono_const 5)) (mono_const 1)) (GridBMachine.price_mono2 (4*(d+2)) (sampleA d))) (rt_mono)) (mono_const 1))
theorem uniformV_mono (d U L N R U' L' N' R':ℕ)
    (hU:U≤U') (hL:L≤L') (hN:N≤N') (hR:R≤R'):
    uniformV d U L N R≤uniformV d U' L' N' R':=by unfold uniformV;gcongr
theorem budget_le_W (d r A v globalN R w W:ℕ)
    (hr:r≤W) (hA:A≤W) (hv:v≤W) (hg:2^v≤W) (hN:globalN≤W) (hR:R≤W) (hw:w≤W):
    budgetP d (uniformV d (scalarU r A v) (scalarU r A v) globalN R) w≤
      budgetP d (uniformV d (4*W+33) (4*W+33) W W) W:=by
  have hU:scalarU r A v≤4*W+33:=by unfold scalarU;omega
  exact budget_mono d _ _ _ _ (uniformV_mono d _ _ _ _ _ _ _ _ hU hU hN hR) hw
end SharpSparseBases.Algorithm.Binary.GridNumericGuard
