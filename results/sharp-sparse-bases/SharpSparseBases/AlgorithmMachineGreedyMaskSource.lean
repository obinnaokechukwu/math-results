module
public import SharpSparseBases.AlgorithmMachineGreedyMaskStep
public import SharpSparseBases.AlgorithmMachineMaskCount
import Mathlib.Tactic

/-! Exact finite set semantics of the actual greedy step, including
the literal integer threshold t of the source parameter enumeration. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GreedyMaskStep
open Turing
open ConditionalTM2 (Ticks)
theorem added_mask {C:ℕ} (S U:Finset (Fin C)):
    GreedyMaskScan.added (Bitmap.mask S) (Bitmap.mask U)=(S\U).card:=by
  unfold GreedyMaskScan.added
  change MaskCount.ones (List.zipWith (Bitmap.bitOp .remove) (Bitmap.mask S) (Bitmap.mask U))=_
  rw [Bitmap.mask_remove,MaskCount.ones_mask]
theorem merged_mask {C:ℕ} (S U:Finset (Fin C)):
    GreedyMaskScan.merged (Bitmap.mask S) (Bitmap.mask U)=Bitmap.mask (S∪U):=
  Bitmap.mask_union S U
theorem encoded_source {C:ℕ} (S U:Finset (Fin C)) (t:ℕ) (r:Register):
    let ok:=decide (t≤(S\U).card)
    ∃ n≤5*C+3*t+14,Ticks (TM2.step machine) n (input (Bitmap.mask S) (Bitmap.mask U) t r)
      (cfg none (some ok) [] (Bitmap.mask (if ok then S∪U else U)) [] [] [] (UnaryThreshold.z t) []) := by
  intro ok
  obtain ⟨n,hn,h⟩:=encoded (Bitmap.mask S) (Bitmap.mask U) t r (by simp [Bitmap.mask_length])
  rw [Bitmap.mask_length] at hn
  refine ⟨n,hn,?_⟩
  unfold output at h
  simp only [added_mask,merged_mask] at h
  have he:Bitmap.mask (if ok then S∪U else U)=if ok then Bitmap.mask (S∪U) else Bitmap.mask U:=by split <;> rfl
  rw [he]
  exact h
theorem checked_threshold_integer {g k t:ℕ} (hg:0<g) (hk:0<k):
    (1-(1-(t:ℚ)/(g*k)))*(g:ℚ)*k=t := by
  have hn:(g:ℚ)*k≠0:=by positivity
  field_simp; ring
end SharpSparseBases.Algorithm.Binary.GreedyMaskStep
