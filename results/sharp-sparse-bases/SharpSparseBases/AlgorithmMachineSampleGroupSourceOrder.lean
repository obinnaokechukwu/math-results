module
public import SharpSparseBases.AlgorithmMachineAdaptiveSampleSource
public import SharpSparseBases.AlgorithmMachineSampleGroupAttemptUniform
public import SharpSparseBases.AlgorithmMachineGridChooseSampleLimits
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
open SharpSparseBases.Algorithm GridChosenSource RawSmallSource RawAuxiliarySource
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
omit [∀i,Fintype (Z i)] in
theorem sample_labels_order (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup):
    let rz:=SingletonSourceOrder.rankEquiv order ho hnd
    (List.ofFn (labels rz (R:=R) (N:=N))).flatten=GreedyBox.canonicalOrder order:=by
  intro rz
  rw [←class_block_order rz,PivotRawClass.block_exact rz]
  congr 1
  exact SingletonSourceOrder.rank_order order ho hnd
omit [∀i,Fintype (Z i)] in
theorem sample_raw_requests (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)):
    rawRequests (SingletonSourceOrder.rankEquiv order ho hnd) inc=reqs order inc:=by
  unfold rawRequests reqs
  rw [sample_labels_order order ho hnd]
omit [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] in
theorem sample_rad_order (order:∀i,List (Z i)):
    LocalGridLookup.rad d R N (fun i=>(order i).length)=axisSizes R N order:=by
  rw [pivot_axis_sizes]
  rfl
theorem sample_rad_counts (b:Fin d→ℕ) (P:ℕ) (hR:R≤P) (hN:N≤P) (hb:∀i,b i≤P):
    ∀i,LocalGridLookup.rad d R N b i≤P:=by
  intro i
  have H:LocalGridLookup.rad d R N b i∈List.ofFn (LocalGridLookup.rad d R N b):=List.mem_ofFn.mpr ⟨i,rfl⟩
  rw [LocalGridLookup.rad_list,LocalGridMembership.dims] at H
  rcases List.mem_cons.mp H with e|e
  · simpa only [e] using hR
  · rcases List.mem_append.mp e with e|e
    · obtain ⟨j,hj⟩:=List.mem_ofFn.mp e
      rw [←hj];exact hb j
    · simp at e
      rw [e];exact hN
end SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
