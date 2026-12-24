module
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter
open scoped Topology
public section
namespace TuranConvex

/-- Every strictly positive sequence tending to zero has a strict
index subsequence whose radii decrease strictly and satisfy the
prescribed harmonic upper bound. This supplies exact interpolation
indices after any geometric compactness subsequence. -/
theorem manuscript_positive_null_sequence_shrinking_subsequence
    (u : ℕ → ℝ) (hu : ∀ n, 0 < u n) (hLim : Tendsto u atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictAnti (fun n => u (φ n)) ∧
      ∀ n, 0 < u (φ n) ∧ u (φ n) < 1/((n:ℝ)+1) := by
  classical
  have hChoice (m : ℕ) (a : ℝ) (ha : 0 < a) :
      ∃ n > m, u n < a := by
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hLim a ha
    let n := max N (m+1)
    have hn : m < n := (Nat.lt_succ_self m).trans_le (le_max_right _ _)
    have h := hN n (le_max_left _ _)
    rw [Real.dist_eq,sub_zero,abs_of_pos (hu n)] at h
    exact ⟨n,hn,h⟩
  let z := Classical.choose (hChoice 0 1 zero_lt_one)
  have hz := Classical.choose_spec (hChoice 0 1 zero_lt_one)
  let next (k m : ℕ) := Classical.choose
    (hChoice m (min (u m) (1/((k:ℝ)+2))) (lt_min (hu m) (by positivity)))
  have hnext (k m : ℕ) : m < next k m ∧
      u (next k m) < min (u m) (1/((k:ℝ)+2)) :=
    Classical.choose_spec
      (hChoice m (min (u m) (1/((k:ℝ)+2))) (lt_min (hu m) (by positivity)))
  let φ : ℕ → ℕ := Nat.rec z (fun k m => next k m)
  have hstep (n : ℕ) : φ (n+1) = next n (φ n) := rfl
  have hmono : StrictMono φ := strictMono_nat_of_lt_succ (fun n => by
    rw [hstep]; exact (hnext n (φ n)).1)
  have hanti : StrictAnti (fun n => u (φ n)) := strictAnti_nat_of_succ_lt (fun n => by
    change u (φ (n+1)) < u (φ n)
    rw [hstep]
    exact (hnext n (φ n)).2.trans_le (min_le_left _ _))
  refine ⟨φ,hmono,hanti,fun n => ⟨hu _,?_⟩⟩
  cases n with
  | zero =>
    have hφ0 : φ 0 = z := rfl
    rw [hφ0,Nat.cast_zero,zero_add,div_one]
    exact hz.2
  | succ n =>
    rw [hstep]
    have hh := (hnext n (φ n)).2.trans_le (min_le_right _ _)
    simpa only [Nat.cast_succ,add_assoc,one_add_one_eq_two] using hh

end TuranConvex
