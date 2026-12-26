module
public import SharpSparseBases.AlgorithmTwoRational
import Mathlib.Tactic

/-! # Initial score weight uses only two integer coefficient sums. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
variable {N R r : ℕ} {Z : Fin 0→Type}

def initialTwoJCount (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k b : ℕ) : ℕ :=
  twoJCount (actualTwoRows T) b k (fun _=>0)

def initialTwoKCount (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k b : ℕ) : ℕ :=
  twoKCount (actualTwoPairs T) b k (fun _=>0)

theorem twoInitialWeight_integer (hN : 0<N) (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k b : ℕ) :
    twoInitialWeight T k b = (2*(initialTwoKCount T k b:ℚ))/(initialTwoJCount T k b:ℚ) := by
  unfold twoInitialWeight
  dsimp only
  rw [coeffCountScore_shared,coeffCountScore_shared]
  unfold initialTwoJCount initialTwoKCount
  have hD : (twoNormalizer N b:ℚ)≠0 := by exact_mod_cast (twoNormalizer_pos hN b).ne'
  have hF : (b.factorial:ℚ)≠0 := by positivity
  by_cases h : (twoJCount (actualTwoRows T) b k (fun _=>0):ℚ)=0
  · rw [h]
    ring_nf
  · field_simp
    field_simp [h]
    ring

theorem initialTwoJCount_pos (hN : 0<N) (hR : 0<R) (k b : ℕ) (hk : 0<k) (hkb : k≤b) (hkr : k≤r)
    (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) :
    0 < initialTwoJCount T k b := by
  have hz : occurrenceCount (fun i : Fin 0=>(Fin.elim0 i : Fin N))=(fun _=>0) := by
    funext i; simp [occurrenceCount]
  have h1 := coeffCountScore_actual T (fun i : Fin 0=>Fin.elim0 i) 1 b k
  have h0 := coeffCountScore_actual T (fun i : Fin 0=>Fin.elim0 i) 0 b k
  rw [hz,coeffCountScore_shared] at h1 h0
  have hJ : (twoJDP b k T (fun i : Fin 0=>Fin.elim0 i):ℚ) =
      (b.factorial:ℚ)*(initialTwoJCount T k b:ℚ)/(twoNormalizer N b:ℚ) := by
    unfold twoScoreDP at h1 h0
    unfold initialTwoJCount
    linear_combination h0-h1
  have hr : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have hc : 0<((r-1).choose (k-1):ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k-1≤r-1)
  have hb : 0<(b.descFactorial k:ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hkb
  have hp : 0<(twoJDP b k T (fun i : Fin 0=>Fin.elim0 i):ℝ) := by
    rw [twoInitialJ_value hN hk]
    positivity
  by_contra! hn
  have he : initialTwoJCount T k b=0 := by omega
  rw [he] at hJ
  have hzero : twoJDP b k T (fun i : Fin 0=>Fin.elim0 i)=0 := by simpa using hJ
  rw [hzero] at hp
  norm_num at hp

def initialTwoWeightFraction (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k b : ℕ)
    (h : 0 < initialTwoJCount T k b) : Fraction :=
  ⟨(2*initialTwoKCount T k b:ℕ),initialTwoJCount T k b,h⟩

theorem initialTwoWeightFraction_value (hN : 0<N) (T : SolvedTable (Fin R) (Fin r) Z (Fin N))
    (k b : ℕ) (h : 0 < initialTwoJCount T k b) :
    (initialTwoWeightFraction T k b h).value=twoInitialWeight T k b := by
  rw [twoInitialWeight_integer hN]
  simp [initialTwoWeightFraction,Fraction.value]

end SharpSparseBases.Algorithm
