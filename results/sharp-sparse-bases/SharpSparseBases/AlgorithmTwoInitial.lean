module
public import SharpSparseBases.AlgorithmTwoSourceSelect
import all SharpSparseBases.WitnessGreedy
import Mathlib.Tactic

/-! # Exact initial unweighted score means.
With no prefix, the word space is equivalent to the entire source sample
space since the intermediate tuple is empty. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {N R r b k : ℕ} {Z : Fin 0→Type}

def emptyPrefixEquiv : (Fin b→Fin N) ≃ UnweightedSample Z (Fin N) (0+b) where
  toFun := completeTwoSample (fun i : Fin 0=>Fin.elim0 i)
  invFun s := fun i=>s.2 (Fin.natAdd 0 i)
  left_inv w := by
    funext i
    change Fin.addCases (motive:=fun _=>Fin N) (fun j : Fin 0=>Fin.elim0 j) w (Fin.natAdd 0 i)=w i
    exact Fin.addCases_right i
  right_inv s := by
    apply Prod.ext
    · funext i
      exact Fin.elim0 i
    · funext i
      refine Fin.addCases (fun j=>Fin.elim0 j) (fun j=>?_) i
      change Fin.addCases (motive:=fun _=>Fin N) (fun j : Fin 0=>Fin.elim0 j) (fun t=>s.2 (Fin.natAdd 0 t)) (Fin.natAdd 0 j)=s.2 (Fin.natAdd 0 j)
      exact Fin.addCases_right j

theorem emptyPrefix_average (g : UnweightedSample Z (Fin N) (0+b)→ℝ) :
    (∑ tail : Fin b→Fin N,g (completeTwoSample (fun i : Fin 0=>Fin.elim0 i) tail))/(N:ℝ)^b=uniformMean g := by
  classical
  unfold uniformMean
  rw [Fintype.card_congr (emptyPrefixEquiv (Z:=Z) (N:=N) (b:=b)).symm]
  simp only [Fintype.card_fun, Fintype.card_fin,Nat.cast_pow]
  congr 1
  exact Fintype.sum_equiv emptyPrefixEquiv _ _ (fun _=>rfl)

theorem twoInitialJ_mean (hN : 0<N) (hk : 0<k) (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) :
    (twoJDP b k T (fun i : Fin 0=>Fin.elim0 i):ℝ)=
      ∑ a : Fin r,uniformMean (fun s : UnweightedSample Z (Fin N) (0+b)=>totalMarkedCount (k:=k) T a s) := by
  rw [twoJDP_source hk hN,emptyPrefix_average (fun s=>∑ a : Fin r,totalMarkedCount (k:=k) T a s),uniformMean_sum]

theorem twoInitialK_mean (hN : 0<N) (hk : 0<k) (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) :
    (twoKDP b k T (fun i : Fin 0=>Fin.elim0 i):ℝ)=
      ∑ a : Fin r,uniformMean (fun s : UnweightedSample Z (Fin N) (0+b)=>(totalMarkedCount (k:=k) T a s)^2) := by
  rw [twoKDP_source hk hN,emptyPrefix_average (fun s=>∑ a : Fin r,(totalMarkedCount (k:=k) T a s)^2),uniformMean_sum]

theorem twoInitialJ_value (hN : 0<N) (hk : 0<k) (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) :
    (twoJDP b k T (fun i : Fin 0=>Fin.elim0 i):ℝ)=
      (r:ℝ)*((R:ℝ)*(((r-1).choose (k-1):ℝ)*(b.descFactorial k:ℝ)/(N:ℝ)^k)) := by
  let _ : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let _ : ∀ i : Fin 0,Fintype (Z i) := fun i=>Fin.elim0 i
  let _ : ∀ i : Fin 0,Nonempty (Z i) := fun i=>Fin.elim0 i
  rw [twoInitialJ_mean hN hk]
  have h (a : Fin r) := totalMarkedCount_mean (b:=0+b) T a hk
  calc
    _ = ∑ a : Fin r,(R:ℝ)*(((r-1).choose (k-1):ℝ)*(b.descFactorial k:ℝ)/(N:ℝ)^k) := by
      apply Finset.sum_congr rfl
      intro a _
      have ha := h a
      simp only [Fintype.card_fin,Nat.zero_add,Nat.zero_add,pow_one] at ha
      convert ha using 1
      congr 1
      apply Subsingleton.elim
    _ = _ := by simp [Fintype.card_fin]

end SharpSparseBases.Algorithm
