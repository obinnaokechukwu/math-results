module
public import SharpSparseBases.AlgorithmMachineAdaptiveCanonicalSource
public import SharpSparseBases.AlgorithmMachineSampleGroupPricePolynomial
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
open AdaptiveRationalHost SampleGroupAttempt
set_option maxHeartbeats 3500000 in
theorem sample_park_poly (d:ℕ):Poly1 (sampleParkP d):=by
  obtain ⟨C,k,h⟩:=SampleGroupAttempt.price_poly d
  have H:Poly1 (fun S=>sampleParkBudget d S (C*(sampleGroupW d S+1)^k) (sampleCalls d)):=by
    sample_poly
  apply p_le H
  intro S
  have hS:=h (sampleGroupW d S)
  unfold sampleParkP sampleParkBudget sampleLoopP FramedPark.price sampleGroupTime
  gcongr
set_option maxHeartbeats 3500000 in
theorem pivot_park_poly (d:ℕ):Poly1 (pivotParkP d):=by
  sample_poly
theorem allInputClock_branch_mono (d S Tp Ts Tp' Ts' callsP callsS:ℕ)
    (hp:Tp≤Tp') (hs:Ts≤Ts'):
    allInputClock d S Tp Ts callsP callsS≤allInputClock d S Tp' Ts' callsP callsS:=by
  unfold allInputClock AdaptiveRationalHost.ordinaryClock AdaptiveRationalHost.totalBound
    generatorBound price AdaptiveScheduler.loopClock
  dsimp only
  gcongr
set_option maxHeartbeats 3500000 in
theorem actual_all_clock_poly (d:ℕ):
    Poly1 (fun S=>allInputClock d S (pivotParkP d S) (sampleParkP d S) 5 (sampleCalls d+1)):=by
  obtain ⟨P,p,hp⟩:=pivot_park_poly d
  obtain ⟨Q,q,hq⟩:=sample_park_poly d
  have H:Poly1 (fun S=>allInputClock d S (P*(S+1)^p) (Q*(S+1)^q) 5 (sampleCalls d+1)):=by
    sample_poly
  exact p_le H (fun S=>allInputClock_branch_mono d S _ _ _ _ _ _ (hp S) (hq S))
theorem auxiliaryClock_branch_mono (d S Tp Ts Tp' Ts' calls:ℕ)
    (hp:Tp≤Tp') (hs:Ts≤Ts'):
    AuxiliaryIngress.auxTapeClock d S Tp Ts calls≤AuxiliaryIngress.auxTapeClock d S Tp' Ts' calls:=by
  unfold AuxiliaryIngress.auxTapeClock AuxiliaryIngress.auxRawClock allInputRawClock
    AdaptiveRationalHost.totalBound generatorBound price AdaptiveScheduler.loopClock
  dsimp only
  gcongr
set_option maxHeartbeats 3500000 in
theorem actual_auxiliary_clock_poly (d:ℕ):∃M k:ℕ,∀ S0 S,
    S≤AuxiliaryHeader.augmentedBudget (d+2) S0→
    AuxiliaryIngress.auxTapeClock d S0 (pivotParkP d S) (sampleParkP d S) (4+5+(sampleCalls d+1))≤M*(S0+1)^k:=by
  obtain ⟨P,p,hp⟩:=pivot_park_poly d
  obtain ⟨Q,q,hq⟩:=sample_park_poly d
  have H:Poly1 (fun S0=>AuxiliaryIngress.auxTapeClock d S0
      (P*(AuxiliaryHeader.augmentedBudget (d+2) S0+1)^p)
      (Q*(AuxiliaryHeader.augmentedBudget (d+2) S0+1)^q) (4+5+(sampleCalls d+1))) :=by
    sample_poly
  obtain ⟨M,k,h⟩:=H
  refine ⟨M,k,fun S0 S hS=>?_⟩
  have hp':pivotParkP d S≤P*(AuxiliaryHeader.augmentedBudget (d+2) S0+1)^p:=
    (hp S).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hq':sampleParkP d S≤Q*(AuxiliaryHeader.augmentedBudget (d+2) S0+1)^q:=
    (hq S).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  exact (auxiliaryClock_branch_mono d S0 _ _ _ _ _ hp' hq').trans (h S0)
end SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
