module
public import SharpSparseBases.AlgorithmTwoLoop
public import SharpSparseBases.AlgorithmTwoListBridge
import Mathlib.Tactic

/-! # Deterministic actual source score at h=2.
The complete chosen sample has at least the source unconditional expected
score. Future words appear only in the proof. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {N R r : ℕ} {Z : Fin 0→Type}

def selectedTwoSample (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (weight : ℚ) (k b : ℕ) :
    Option (Fin b→Fin N) :=
  selectedCountWord (actualTwoRows T) (actualTwoPairs T) weight k b (fun _=>0)

theorem selectedTwoSample_preserves (hN : 0<N)
    (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (weight : ℚ) (k b : ℕ) (hk' : 0<k) :
    ∃ w, selectedTwoSample T weight k b=some w ∧
      (twoScoreDP b k T (fun i : Fin 0=>Fin.elim0 i) weight:ℝ) ≤
      (weight:ℝ)*(∑ a : Fin r,totalMarkedCount (k:=k) T a
        (completeTwoSample w (fun i : Fin 0=>Fin.elim0 i)))-
        ∑ a : Fin r,(totalMarkedCount (k:=k) T a
        (completeTwoSample w (fun i : Fin 0=>Fin.elim0 i)))^2 := by
  obtain ⟨w,hw,hle⟩:=selectedCountWord_preserves hN (actualTwoRows T) (actualTwoPairs T) weight k b (fun _=>0)
  refine ⟨w,hw,?_⟩
  have hzero : occurrenceCount (fun i : Fin 0=>(Fin.elim0 i : Fin N))=(fun _=>0) := by
    funext i
    simp [occurrenceCount]
  have hstart := coeffCountScore_actual T (fun i : Fin 0=>Fin.elim0 i) weight b k
  rw [hzero] at hstart
  rw [hstart] at hle
  simp only [zero_add] at hle
  rw [←coeffCountScore_zero hN,coeffCountScore_actual T w weight 0 k] at hle
  have hr : (twoScoreDP b k T (fun i : Fin 0=>Fin.elim0 i) weight:ℝ) ≤
      (twoScoreDP 0 k T w weight:ℝ) := by exact_mod_cast hle
  rw [twoScoreDP_source (l:=0) hk' hN T w weight] at hr
  have hd : (default : Fin 0→Fin N)=(fun i=>Fin.elim0 i) := by funext i; exact Fin.elim0 i
  simpa [hd] using hr

end SharpSparseBases.Algorithm
