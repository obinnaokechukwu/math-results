module
public import Erdos1189.PrimeWindow
public import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset
open scoped BigOperators

theorem largePrimes_card_le_primeCounting (X:ℕ) :
    (largePrimes X).card≤Nat.primeCounting X := by
  rw [←Nat.primesLE_card_eq_primeCounting]
  apply card_le_card
  intro p hp
  have hr:=mem_filter.mp hp
  exact Nat.mem_primesLE.mpr ⟨(mem_Icc.mp hr.1).2,hr.2.1⟩

/-- A direct stock Chebyshev estimate, adequate for the integer-floor
error. This does not need the leading-constant prime number theorem. -/
theorem largePrimes_card_bound {X:ℕ} (hX:4≤X) :
    ((largePrimes X).card:ℝ)≤(2*Real.log 4+2)*(X:ℝ)/Real.log (X:ℝ) := by
  have hX4:(4:ℝ)≤(X:ℝ):=by exact_mod_cast hX
  have hX1:1<(X:ℝ):=by linarith
  have hX0:0<(X:ℝ):=by linarith
  have hlog:0<Real.log (X:ℝ):=Real.log_pos hX1
  have hs:Real.sqrt (X:ℝ)≤2*(X:ℝ)/Real.log (X:ℝ) := by
    have hspos:0<Real.sqrt (X:ℝ):=Real.sqrt_pos.2 hX0
    have h:=Real.log_le_sub_one_of_pos hspos
    rw [Real.log_sqrt hX0.le] at h
    apply (le_div_iff₀ hlog).mpr
    have h' : Real.log (X:ℝ)≤2*Real.sqrt (X:ℝ) := by linarith
    have hh := mul_le_mul_of_nonneg_left h' hspos.le
    nlinarith [Real.sq_sqrt hX0.le]
  have hp:=Chebyshev.pi_le_log4_mul_div (x:=(X:ℝ)) hX1
  rw [Nat.floor_natCast,Real.log_sqrt hX0.le] at hp
  have hcard:((largePrimes X).card:ℝ)≤(Nat.primeCounting X:ℝ):=by exact_mod_cast largePrimes_card_le_primeCounting X
  calc
    _ ≤ _ := hcard
    _ ≤ Real.log 4*(X:ℝ)/(Real.log (X:ℝ)/2)+Real.sqrt (X:ℝ) := hp
    _ ≤ Real.log 4*(X:ℝ)/(Real.log (X:ℝ)/2)+2*(X:ℝ)/Real.log (X:ℝ) := add_le_add_right hs _
    _ = _ := by field_simp

theorem available_card_add_removed {X:ℕ} (hX:1≤X) :
    ((availableModuli X).card:ℝ)+∑ p∈largePrimes X,((X/p:ℕ):ℝ)=(X:ℝ)-1 := by
  have hsub : (largePrimes X).biUnion (largeMultiples X) ⊆ Icc 2 X := by
    intro n hn
    obtain ⟨p,hp,hnp⟩:=mem_biUnion.mp hn
    exact largeMultiples_subset hp hnp
  have hCount := card_sdiff_add_card_eq_card hsub
  rw [←availableModuli_sdiff,card_biUnion (largeMultiples_pairwiseDisjoint X)] at hCount
  have he:∑ p∈largePrimes X,(largeMultiples X p).card =
      ∑ p∈largePrimes X,X/p := by
    apply sum_congr rfl
    intro p hp
    exact card_largeMultiples (mem_filter.mp hp).2.1.pos
  rw [he,Nat.card_Icc] at hCount
  have hR := congrArg (fun n:ℕ=>(n:ℝ)) hCount
  push_cast [Nat.cast_sub (show 2≤X+1 by omega)] at hR
  rw [Nat.cast_sub hX,Nat.cast_one] at hR
  exact hR

theorem primeWindow_floor_error (X:ℕ) :
    (∑ p∈largePrimes X,((X/p:ℕ):ℝ))≤(X:ℝ)*(∑ p∈largePrimes X,(p:ℝ)⁻¹) ∧
      (X:ℝ)*(∑ p∈largePrimes X,(p:ℝ)⁻¹)≤
        (∑ p∈largePrimes X,((X/p:ℕ):ℝ))+((largePrimes X).card:ℝ) := by
  have hf (p:ℕ) (hp:p∈largePrimes X) :
      ((X/p:ℕ):ℝ)≤(X:ℝ)/(p:ℝ) ∧ (X:ℝ)/(p:ℝ)≤((X/p:ℕ):ℝ)+1 := by
    have h := (mem_filter.mp hp).2.1
    have hpos:0≤(X:ℝ)/(p:ℝ):=by positivity
    have hlo := Nat.floor_le hpos
    have hhi := Nat.lt_floor_add_one ((X:ℝ)/(p:ℝ))
    rw [Nat.floor_div_natCast,Nat.floor_natCast] at hlo hhi
    exact ⟨hlo,hhi.le⟩
  have hL : (X:ℝ)*(∑ p∈largePrimes X,(p:ℝ)⁻¹)=
      ∑ p∈largePrimes X,(X:ℝ)/(p:ℝ) := by
    rw [Finset.mul_sum]
    simp only [div_eq_mul_inv]
  rw [hL]
  constructor
  · exact sum_le_sum fun p hp => (hf p hp).1
  · calc
      _ ≤ ∑ p∈largePrimes X,(((X/p:ℕ):ℝ)+1) := sum_le_sum fun p hp => (hf p hp).2
      _ = _ := by rw [Finset.sum_add_distrib];simp

/-- Available modulus counting (natural cutoff): the actual error
around (1−log 2) X is bounded by C X/log X. -/
theorem availableModuli_card_error :
    ∃ C:ℝ,0≤C ∧ ∀ X:ℕ,4≤X→
      |((availableModuli X).card:ℝ)-(1-Real.log 2)*(X:ℝ)|≤C*(X:ℝ)/Real.log (X:ℝ) := by
  obtain ⟨K,hK,hprime⟩:=primeWindow_reciprocal_error
  let P:=2*Real.log 4+2
  have hP:0≤P:=by unfold P;positivity
  refine ⟨K+P+1,by positivity,?_⟩
  intro X hX
  have hX1:1≤X:=by omega
  have hX4:(4:ℝ)≤(X:ℝ):=by exact_mod_cast hX
  have hX0:0<(X:ℝ):=by linarith
  let A:=Real.log (X:ℝ)
  have hA:0<A:=Real.log_pos (by linarith)
  have hOne:1≤(X:ℝ)/A:=(le_div_iff₀ hA).mpr (by simpa using Real.log_le_self hX0.le)
  let L:=∑ p∈largePrimes X,(p:ℝ)⁻¹
  have herr:=hprime X hX
  change |L-Real.log 2|≤K/A at herr
  have hscaled:|(X:ℝ)*L-(X:ℝ)*Real.log 2|≤K*(X:ℝ)/A := by
    rw [←mul_sub,abs_mul,abs_of_pos hX0]
    exact (mul_le_mul_of_nonneg_left herr hX0.le).trans_eq (by ring)
  obtain ⟨hlo,hhi⟩:=abs_le.mp hscaled
  have hc:=largePrimes_card_bound hX
  change ((largePrimes X).card:ℝ)≤P*(X:ℝ)/A at hc
  obtain ⟨hf₁,hf₂⟩:=primeWindow_floor_error X
  change _≤(X:ℝ)*L at hf₁
  change (X:ℝ)*L≤_ at hf₂
  have he:=available_card_add_removed hX1
  change |((availableModuli X).card:ℝ)-(1-Real.log 2)*(X:ℝ)|≤(K+P+1)*(X:ℝ)/A
  rw [abs_le]
  have hd:(K+P+1)*(X:ℝ)/A=K*(X:ℝ)/A+P*(X:ℝ)/A+(X:ℝ)/A := by ring
  rw [hd]
  have hpnonneg:0≤P*(X:ℝ)/A:=by positivity
  constructor <;> linarith

end Erdos1189
