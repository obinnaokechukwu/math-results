module
public import Erdos1189.DivisorSupply
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- Exact lower count of the actual (prime subset, multiplier) pairs. -/
theorem divisor_pairs_count_lower (F:Finset (Finset ℕ)) (X:ℕ)
    (hF:∀ P∈F,∀ p∈P,0<p) :
    (∑ P∈F,X/(∏ p∈P,p)) ≤ (divisorPairs F X).card := by
  classical
  have hmap : ∀ z∈divisorPairs F X,z.1∈F :=
    fun z hz=>(mem_divisorPairs.mp hz).1
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  apply Finset.sum_le_sum
  intro P hP
  have hm:0<∏ p∈P,p:=Finset.prod_pos (hF P hP)
  have hc : (Finset.Icc 1 (X/(∏ p∈P,p))).card = X/(∏ p∈P,p) := by simp
  rw [←hc]
  apply Finset.card_le_card_of_injOn (fun v => (P,v))
  · intro v hv
    have h:=Finset.mem_Icc.mp hv
    exact Finset.mem_filter.mpr ⟨mem_divisorPairs.mpr
      ⟨hP,h.1,h.2.trans (Nat.div_le_self _ _),h.2⟩,rfl⟩
  · intro a _ b _ h
    exact congrArg Prod.snd h

/-- Floor loss at most a constant factor, uniformly for actual
integer products P at most X. -/
theorem div_cast_half_lower (X m:ℕ) (hm:0<m) (hX:m≤X) :
    (X:ℝ)/(2*(m:ℝ)) ≤ (X/m:ℕ) := by
  have hq:1≤X/m:=(Nat.one_le_div_iff hm).mpr hX
  have hr:=Nat.mod_lt X hm
  have he:=Nat.mod_add_div X m
  have hbound:X≤2*m*(X/m):=by
    have hqm:m≤m*(X/m):=by simpa using Nat.mul_le_mul_left m hq
    rw [Nat.mul_assoc]
    omega
  have hbound':(X:ℝ)≤2*(m:ℝ)*((X/m:ℕ):ℝ):=by exact_mod_cast hbound
  exact (div_le_iff₀ (by positivity:0<2*(m:ℝ))).mpr (by linarith)

/-- The complete finite quantitative form of the divisor supply.
A positive reciprocal-product mass immediately gives a linear
fraction of X actual divisors through X. -/
theorem divisor_supply_finite (F:Finset (Finset ℕ)) (A B V X Y K:ℕ)
    (hA:2≤A) (hB:1≤B) (hK:X<A^(K+1)) (hY:B*V≤Y)
    (hF:∀ P∈F,∀ p∈P,p.Prime ∧ A≤p ∧ p≤B)
    (hV:∀ P∈F,X/(∏ p∈P,p)≤V)
    (hX:∀ P∈F,(∏ p∈P,p)≤X) :
    (X:ℝ)/2*(∑ P∈F,((∏ p∈P,p:ℕ):ℝ)⁻¹) ≤
      (2:ℝ)^K*(boundedBaseDivisors Y X).card := by
  have hcount:=divisor_pairs_count_lower F X (fun P hP p hp=>(hF P hP p hp).1.pos)
  have hdiv:=divisor_pairs_bounded F A B V X Y K hA hB hK hY hF hV
  have hNat:=hcount.trans hdiv
  have hReal : (∑ P∈F,((X/(∏ p∈P,p)):ℕ):ℝ) ≤
      (2:ℝ)^K*(boundedBaseDivisors Y X).card := by exact_mod_cast hNat
  apply le_trans _ hReal
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro P hP
  have hm:0<∏ p∈P,p:=Finset.prod_pos (fun p hp=>(hF P hP p hp).1.pos)
  have hh:=div_cast_half_lower X (∏ p∈P,p) hm (hX P hP)
  simpa only [div_eq_mul_inv, mul_inv, mul_assoc] using hh

end Erdos1189
