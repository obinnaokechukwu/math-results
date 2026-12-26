module
public import SharpSparseBases.AlgorithmTwoInitial
public import SharpSparseBases.AlgorithmTwoRowGreedy
import all SharpSparseBases.WitnessGreedy
import Mathlib.Tactic

/-! # Direct h=2 candidate with the exact source coefficient ratio.
Initial J and K are evaluated by coefficient DPs. Their ratio determines
the sample score and the resulting deterministic row scan. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {N R r : ℕ} {Z : Fin 0→Type}

def twoInitialWeight (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k b : ℕ) : ℚ :=
  let score := fun weight=>coeffCountScore (actualTwoRows T) (actualTwoPairs T) weight b k (fun _=>0)
  (-2 : ℚ) * score 0 / (score 1 - score 0)

theorem twoInitialWeight_eq (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k b : ℕ) :
    twoInitialWeight T k b =
      2*twoKDP b k T (fun i : Fin 0=>Fin.elim0 i)/twoJDP b k T (fun i : Fin 0=>Fin.elim0 i) := by
  unfold twoInitialWeight
  have hz : occurrenceCount (fun i : Fin 0=>(Fin.elim0 i : Fin N))=(fun _=>0) := by
    funext i; simp [occurrenceCount]
  have h0 := coeffCountScore_actual T (fun i : Fin 0=>Fin.elim0 i) 0 b k
  have h1 := coeffCountScore_actual T (fun i : Fin 0=>Fin.elim0 i) 1 b k
  rw [hz] at h0 h1
  dsimp only
  rw [h0,h1]
  unfold twoScoreDP
  ring_nf

def directTwoCandidate (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (δ : ℚ) (k b : ℕ) :
    Option ((Fin b→Fin N)×Finset (Fin R)) := do
  let w ← selectedTwoSample T (twoInitialWeight T k b) k b
  pure (w,selectRows (twoRowCover T w) ((1-δ)*k))

/-- Scalar completion of the source proof for the selected exact score. -/
theorem twoSelected_score_bound (r J0 K0 J K C : ℝ)
    (hr : 0≤r) (hJ0 : 0<J0) (hK0 : 0<K0) (hK : 0≤K)
    (hcap : K0*r≤C*J0^2) (hscore : K0≤(2*K0/J0)*J-K) :
    0<J ∧ K*r≤C*J^2 := by
  have hcoef : 0<2*K0/J0 := by positivity
  have hp : 0<(2*K0/J0)*J := by linarith
  refine ⟨(pos_of_mul_pos_right hp hcoef.le),?_⟩
  have hscore' : K*J0^2≤K0*J^2 := by
    have h : K*J0≤2*K0*J-K0*J0 := by
      have ht := mul_le_mul_of_nonneg_right hscore hJ0.le
      have he : ((2*K0/J0)*J-K)*J0 = 2*K0*J-K*J0 := by field_simp
      rw [he] at ht
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h hJ0.le,mul_nonneg hK0.le (sq_nonneg (J-J0))]
  have hh := (mul_le_mul_of_nonneg_right hscore' hr).trans (by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_right hcap (sq_nonneg J))
  have hp0 : 0<J0^2 := by positivity
  apply le_of_mul_le_mul_right _ hp0
  nlinarith

end SharpSparseBases.Algorithm
