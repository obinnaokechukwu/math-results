module
public import SharpSparseBases.AlgorithmDP
import Mathlib.Tactic

/-! # Uniform exact bit width of every retained coefficient
The factors' total weight bounds every intermediate coefficient. This is
an arithmetic size theorem, not an execution-cost substitution. -/
@[expose] public section
namespace SharpSparseBases.Algorithm

theorem factorWeight_le {f : Factor} {T W : ℕ} (hT : f.length≤T)
    (hW : ∀ m∈f,m.2≤2^W) : factorWeight f≤T*2^W := by
  unfold factorWeight
  have h : (f.map Prod.snd).sum ≤ f.length*2^W := by
    induction f with
    | nil => simp
    | cons m fs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [Nat.add_mul]
      exact Nat.add_le_add (hW m (by simp)) (ih (by simp_all [List.length_cons]; omega)
        (fun a ha=>hW a (by simp [ha]))) |> fun q => by simpa [Nat.add_comm] using q
  exact h.trans (Nat.mul_le_mul_right _ hT)

theorem totalWeight_pow {fs : List Factor} {T W : ℕ}
    (hT : ∀ f∈fs,f.length≤2^T) (hW : ∀ f∈fs,∀ m∈f,m.2≤2^W) :
    totalWeight fs ≤ 2^(fs.length*(T+W)) := by
  induction fs with
  | nil => simp [totalWeight]
  | cons f fs ih =>
    have hf := factorWeight_le (hT f (by simp)) (hW f (by simp))
    rw [←pow_add] at hf
    change factorWeight f*totalWeight fs≤_
    rw [List.length_cons,Nat.add_mul,pow_add]
    have hs := ih (fun f hf=>hT f (by simp [hf])) (fun f hf=>hW f (by simp [hf]))
    simpa [mul_comm] using Nat.mul_le_mul hf hs

theorem coefficientDP_word_fits {fs : List Factor} {T W : ℕ} (caps q : Degree)
    (hq : BoundedDegree caps q) (hT : ∀ f∈fs,f.length≤2^T)
    (hW : ∀ f∈fs,∀ m∈f,m.2≤2^W) :
    lookup (coefficientDP caps fs) q < 2^(fs.length*(T+W)+1) := by
  have h := (coefficientDP_bounded caps fs q hq).trans (totalWeight_pow hT hW)
  rw [pow_succ]
  have hp : 0<2^(fs.length*(T+W)) := by positivity
  omega

end SharpSparseBases.Algorithm
