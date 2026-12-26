module
public import SharpSparseBases.AlgorithmMachineGridChooseSampleLimits
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridPrep
open GridJobs
set_option maxHeartbeats 1500000
/-- A polynomial envelope in actual scalar width and explicit finite domain size.
The coefficient and degree may depend on fixed arity and moment exponent only. -/
def Poly (f:ℕ→ℕ→ℕ):Prop:=∃ C k:ℕ,∀ U w,f U w≤C*(U+w+1)^k
theorem poly_const (C:ℕ):Poly (fun _ _=>C):=⟨C,0,by intro U w;simp⟩
theorem poly_U:Poly (fun U _=>U):=⟨1,1,by intro U w;simp;omega⟩
theorem poly_w:Poly (fun _ w=>w):=⟨1,1,by intro U w;simp;omega⟩
theorem poly_add {f g:ℕ→ℕ→ℕ} (hf:Poly f) (hg:Poly g):Poly (fun U w=>f U w+g U w):=by
  obtain ⟨C,k,hC⟩:=hf;obtain ⟨D,l,hD⟩:=hg
  refine ⟨C+D,k+l,fun U w=>?_⟩
  have hpos:0<U+w+1:=by omega
  have h₁:=Nat.mul_le_mul_left C (Nat.pow_le_pow_right hpos (show k≤k+l by omega))
  have h₂:=Nat.mul_le_mul_left D (Nat.pow_le_pow_right hpos (show l≤k+l by omega))
  rw [Nat.add_mul]
  exact Nat.add_le_add ((hC U w).trans h₁) ((hD U w).trans h₂)
theorem poly_mul {f g:ℕ→ℕ→ℕ} (hf:Poly f) (hg:Poly g):Poly (fun U w=>f U w*g U w):=by
  obtain ⟨C,k,hC⟩:=hf;obtain ⟨D,l,hD⟩:=hg
  refine ⟨C*D,k+l,fun U w=>?_⟩
  calc f U w*g U w≤(C*(U+w+1)^k)*(D*(U+w+1)^l):=Nat.mul_le_mul (hC U w) (hD U w)
       _=_:=by rw [pow_add];ring
theorem poly_pow {f:ℕ→ℕ→ℕ} (hf:Poly f) (n:ℕ):Poly (fun U w=>(f U w)^n):=by
  induction n with
  | zero=>simpa using poly_const 1
  | succ n ih=>simp only [pow_succ];exact poly_mul ih hf
theorem site_poly (K:ℕ):Poly (fun U _=>LocalRoutedAtom.siteBound K U):=by
  unfold LocalRoutedAtom.siteBound
  exact (poly_add (poly_add (poly_mul (poly_const (K)) (poly_add (poly_add (poly_mul (poly_pow (poly_add poly_U (poly_const 1)) (K)) (poly_add (poly_mul (poly_const 2) poly_U) (poly_const 3))) (poly_mul (poly_const 2) poly_U)) (poly_const 5))) (poly_mul (poly_const 2) (poly_pow poly_U (K)))) (poly_const 12))
theorem routed_poly (J K:ℕ):Poly (fun U _=>LocalRoutedAtom.clockBound J K U):=by
  unfold LocalRoutedAtom.clockBound
  exact (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_mul (poly_const (J*K)) (poly_add (poly_mul (poly_const 2) poly_U) (poly_const 4))) (poly_const 1)) (poly_mul (poly_const (J)) (site_poly K))) (poly_const 1)) (poly_mul (poly_const (J*K)) (poly_add poly_U (poly_const 1)))) (poly_const 1)) (poly_const 1))
theorem step_poly (L P J K:ℕ):Poly (fun U _=>GridOccurrenceLoop.stepBound L P J K U):=by
  unfold GridOccurrenceLoop.stepBound
  exact (poly_add (poly_add (poly_add (routed_poly J K) (poly_mul (poly_const (P)) (poly_add (poly_mul (poly_const 8) poly_U) (poly_const 12)))) (poly_mul (poly_const (L)) (poly_add poly_U (poly_const 2)))) (poly_const 5))
theorem cycle_poly (d a J P M:ℕ):Poly (fun U w=>GridJobIteration.cycleP d a J P M U (GridJobIteration.frameP d U w) w):=by
  unfold GridJobIteration.cycleP GridJobIteration.frameP GridJobIteration.initOneP GridOnlineStep.price
  exact (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_mul (poly_const (J*GridDynamicOwners.K d)) (poly_add (poly_mul (poly_const 2) poly_U) (poly_const 4))) (poly_const 1)) (poly_mul (poly_const (J*d)) (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_mul poly_U (poly_add poly_U (poly_const 3))) (poly_add poly_U (poly_const 3))) (poly_add (poly_add (poly_mul poly_U (poly_add poly_U (poly_const 2))) (poly_add poly_U (poly_const 2))) (poly_const 1))) poly_U) (poly_const 2)) (poly_mul (poly_const 2) poly_U)) (poly_const 8)))) (poly_const (2*(J*d)))) (poly_const 5)) (poly_mul (poly_pow poly_U (J*d)) (step_poly (J*d) P J (d+2)))) (poly_mul (poly_mul (poly_const 2) (poly_pow poly_U (2*(a+1)*d))) (poly_add (poly_mul (poly_const 2) poly_w) (poly_const 3)))) (poly_const 7)) (poly_mul (poly_const 40) (poly_pow poly_w (2)))) (poly_mul (poly_const 58) poly_w)) (poly_const 37)) (poly_add (poly_add (poly_mul (poly_const 80) (poly_pow poly_w (2))) (poly_mul (poly_const 116) poly_w)) (poly_const 73))) (poly_mul (poly_const 2) poly_w)) (poly_const 5)) (poly_mul (poly_const (Fintype.card (GridDynamicOwners.RouteBank d J M))) (poly_add (poly_add (poly_add (poly_add (poly_add poly_w (poly_pow poly_U (d+2))) (poly_mul poly_U (poly_add poly_U (poly_const 2)))) (poly_const 1)) poly_U) (poly_const 1)))) (poly_mul (poly_const 4) poly_w)) (poly_const 8)) (poly_mul (poly_const (M)) (poly_add poly_U (poly_const 2)))) (poly_const 2))
theorem raw_stage_poly (d a:ℕ):Poly (GridSourceMaster.rawStageP d a):=by
  unfold GridSourceMaster.rawStageP
  exact (poly_add (poly_mul (poly_pow poly_U (1+1*(d+1))) (cycle_poly d a 1 (GridSourceMaster.pairCard 1 d) (1+1*(d+1)))) (poly_const 1))
theorem within_stage_poly (d a:ℕ):Poly (GridSourceMaster.withinStageP d a):=by
  unfold GridSourceMaster.withinStageP
  exact (poly_add (poly_mul (poly_pow poly_U (1+2*(d+1))) (poly_add (poly_add (poly_add (cycle_poly d a 2 (GridSourceMaster.pairCard 2 d) (1+2*(d+1))) (poly_mul (poly_const (d)) (poly_add (poly_mul (poly_const 8) poly_U) (poly_const 12)))) (poly_mul (poly_const 4) poly_U)) (poly_const 10))) (poly_const 1))
theorem cross_stage_poly (d a:ℕ):Poly (GridSourceMaster.crossStageP d a):=by
  unfold GridSourceMaster.crossStageP
  exact (poly_add (poly_mul (poly_pow poly_U (2+a*(d+(d+1)))) (poly_add (poly_add (poly_add (poly_add (cycle_poly d a (a*2) (GridSourceMaster.pairCard (a*2) d) (2+a*(d+(d+1)))) (poly_mul (poly_const (Fintype.card (GridJobs.allDistinctPair (a*2)))) (poly_add (poly_mul (poly_const 4) poly_U) (poly_const 5)))) (poly_mul (poly_const 4) poly_U)) (poly_mul (poly_const 2) poly_w)) (poly_const 13))) (poly_const 1))
theorem restored_poly (d a:ℕ):Poly (GridSourceMaster.restoredClockP d a):=by
  unfold GridSourceMaster.restoredClockP GridSourceMaster.stageP
  exact (poly_mul (poly_const (d+2)) (poly_add (poly_mul (poly_add (poly_add (poly_pow poly_U (1+1*(d+1))) (poly_pow poly_U (1+2*(d+1)))) (poly_pow poly_U (2+a*(d+(d+1))))) (poly_add (poly_add (raw_stage_poly d a) (within_stage_poly d a)) (cross_stage_poly d a))) (poly_const 1)))
theorem candidate_poly (d a:ℕ):Poly (GridCandidateMaster.candidateP d a):=by
  unfold GridCandidateMaster.candidateP GridCandidateMaster.replaceP
  exact (poly_add (poly_add (poly_add (poly_add (poly_add (poly_mul (poly_const 2) poly_U) (poly_const 9)) (poly_add (poly_add (poly_add (poly_mul poly_U (poly_add poly_U (poly_const 3))) (poly_mul poly_U (poly_add poly_U (poly_const 2)))) (poly_mul (poly_const 3) poly_U)) (poly_const 8))) (poly_add (restored_poly d a) (poly_const 1))) (poly_add (poly_add (poly_mul (poly_const 42) poly_w) (poly_mul (poly_const 3) poly_U)) (poly_const 58))) (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_mul poly_U (poly_add poly_U (poly_const 3))) (poly_mul poly_U (poly_add poly_U (poly_const 2)))) (poly_mul (poly_const 3) poly_U)) (poly_const 8)) (poly_mul (poly_const (Fintype.card GridLedgerReset.Bank)) (poly_add poly_w (poly_const 1)))) (poly_mul (poly_const 6) poly_w)) (poly_const 12)))
theorem price_poly (d a:ℕ):Poly (price d a):=by
  unfold price GridSlotsLoop.gridClockP GridSlotsLoop.slotsP GridSlotsLoop.axisP GridRankLoop.slotP
    GridRankLoop.scanP GridCandidateMaster.replaceP
  exact (poly_add (poly_add (poly_add (poly_mul (poly_const (Ncmd d a)) (poly_add (poly_mul (poly_const 2) (poly_add poly_U poly_w)) (poly_const 5))) (poly_const 1)) (poly_add (poly_add (poly_mul (poly_const (d)) (poly_add (poly_add (poly_mul (poly_const 3) poly_U) (poly_const 5)) (poly_mul poly_U (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_mul (poly_const 2) poly_U) (poly_const 4)) (poly_mul poly_U (poly_add (candidate_poly d a) (poly_const 1)))) (poly_mul (poly_const 2) poly_U)) (poly_const 9)) (poly_add (poly_add (poly_add (poly_mul poly_U (poly_add poly_U (poly_const 3))) (poly_mul poly_U (poly_add poly_U (poly_const 2)))) (poly_mul (poly_const 3) poly_U)) (poly_const 8))) (poly_mul (poly_const (Fintype.card GridRankLoop.Clean)) (poly_add (poly_add poly_U poly_w) (poly_const 1)))) (poly_const 2)) (poly_const 1))))) (poly_mul (poly_const (d)) (poly_add (poly_mul (poly_const 2) (poly_add (poly_mul poly_U (poly_add poly_U (poly_const 2))) (poly_const 1))) (poly_const 3)))) (poly_const 2))) (poly_const 1))
theorem initial_poly (d:ℕ):Poly (fun U w=>initialP d U w):=by
  unfold initialP
  exact (poly_add (poly_add (poly_pow poly_U (d+2)) poly_U) poly_w)
theorem tape_poly (d a:ℕ):Poly (fun U w=>tapeClock (initialP d U w) (price d a U w)):=by
  unfold tapeClock
  exact (poly_mul (price_poly d a) (poly_add (poly_const 1) (poly_mul (poly_const 4) (poly_add (poly_mul (poly_const 2) (poly_add (initial_poly d) (poly_mul (price_poly d a) (poly_const 4)))) (poly_const 3)))))
theorem choose_clock_compact (d a D q:ℕ) : ∃ C k:ℕ,∀ S w, w≤D*(S+1)^q →
    tapeClock (initialP d (rawGridBound d S) w) (price d a (rawGridBound d S) w) ≤ C*(S+1)^k:=by
  obtain ⟨C,k,h⟩:=tape_poly d a
  let e:=2*(d+2)+d+1+q
  refine ⟨C*(D+2)^k,e*k,fun S w hw=>?_⟩
  have hp:0<S+1:=by omega
  have hU:rawGridBound d S≤(S+1)^e:=Nat.pow_le_pow_right hp (by unfold e;omega)
  have hw':w≤D*(S+1)^e:=hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by unfold e;omega)))
  have h1:1≤(S+1)^e:=Nat.one_le_pow _ _ hp
  have hbase:rawGridBound d S+w+1≤(D+2)*(S+1)^e:=by rw [Nat.add_mul];omega
  calc
    _≤C*(rawGridBound d S+w+1)^k:=h _ _
    _≤C*((D+2)*(S+1)^e)^k:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
    _=_:=by rw [mul_pow,pow_mul];ring
end SharpSparseBases.Algorithm.Binary.GridPrep
