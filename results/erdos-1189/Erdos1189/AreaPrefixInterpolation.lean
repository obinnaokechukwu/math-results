module
public import Erdos1189.AreaModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open Finset

/-- Exact fractional prefix of length x, indexed at zero; the jth
positive digit gets the increment between its two endpoints. -/
noncomputable def prefixFraction (x:ℝ) (n:ℕ) : ℝ :=
  min ((n:ℝ)+1) x-min (n:ℝ) x

theorem prefixFraction_bounds (x:ℝ) (n:ℕ) :
    0≤prefixFraction x n∧prefixFraction x n≤1 := by
  unfold prefixFraction
  constructor
  · exact sub_nonneg.mpr (min_le_min (by linarith) le_rfl)
  · by_cases hx:x≤(n:ℝ)
    · rw [min_eq_right hx,min_eq_right (show x≤(n:ℝ)+1 by linarith)]
      norm_num
    · rw [min_eq_left (le_of_not_ge hx)]
      linarith [min_le_left ((n:ℝ)+1) x]

theorem prefixFraction_sum (x:ℝ) (hx:0≤x) (e:ℕ) :
    (∑ n∈range e,prefixFraction x n)=min (e:ℝ) x := by
  induction e with
  | zero=>simp [min_eq_left hx]
  | succ e ih =>
    rw [sum_range_succ,ih,prefixFraction,Nat.cast_succ]
    ring

theorem segmentGain_sum (e:ℕ) :
    (∑ n∈range e,segmentGain (n+1))=Real.log ((e:ℝ)+1) := by
  induction e with
  | zero=>simp
  | succ e ih=>
    rw [sum_range_succ,ih,segmentGain,←Real.log_mul (by positivity) (by positivity)]
    congr 1
    push_cast
    field_simp

/-- At reduced cost ratio (p−2)/(p−1), the exact prefix rise loses
at most 1/(p−2), uniformly in the number of available digits. -/
theorem prefixFraction_rise_loss (p e:ℕ) (hp:5≤p) :
    Real.log ((e:ℝ)+1) -
      (∑ n∈range e,segmentGain (n+1)*prefixFraction ((e:ℝ)*((p:ℝ)-2)/((p:ℝ)-1)) n)
      ≤1/((p:ℝ)-2) := by
  let x:ℝ:=(e:ℝ)*((p:ℝ)-2)/((p:ℝ)-1)
  have hpR:(5:ℝ)≤(p:ℝ):=by exact_mod_cast hp
  have hP1:0<(p:ℝ)-1:=by linarith
  have hP2:0<(p:ℝ)-2:=by linarith
  by_cases he:e=0
  · subst e
    simp
    linarith
  have he0:0<(e:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero he
  have hx0:0<x:=div_pos (mul_pos he0 hP2) hP1
  have hxe:x≤e:=by
    unfold x
    apply (div_le_iff₀ hP1).mpr
    nlinarith
  have hsum:=prefixFraction_sum x hx0.le e
  rw [min_eq_right hxe] at hsum
  change Real.log ((e:ℝ)+1)-(∑ n∈range e,segmentGain (n+1)*prefixFraction x n)≤_
  rw [←segmentGain_sum,←sum_sub_distrib]
  have hterm (n:ℕ) : segmentGain (n+1)-segmentGain (n+1)*prefixFraction x n≤
      (1-prefixFraction x n)/x := by
    have hα:=prefixFraction_bounds x n
    by_cases h:((n+1:ℕ):ℝ)≤x
    · have h' : ((n:ℝ)+1)≤x:=by simpa only [Nat.cast_succ] using h
      have heq:prefixFraction x n=1:=by
        unfold prefixFraction
        rw [min_eq_left h',min_eq_left (by linarith)]
        ring
      rw [heq]
      ring_nf
      exact le_rfl
    · have hnx:x<(n+1:ℕ):=lt_of_not_ge h
      have hG:= (segmentGain_bounds (Nat.zero_lt_succ n)).2
      have hGx : segmentGain (n+1)≤1/x:=
        hG.trans (one_div_le_one_div_of_le hx0 hnx.le)
      have hh:=mul_le_mul_of_nonneg_right hGx (sub_nonneg.mpr hα.2)
      calc
        _ = segmentGain (n+1)*(1-prefixFraction x n) := by ring
        _ ≤ (1/x)*(1-prefixFraction x n) := hh
        _ = _ := by ring
  calc
    _ ≤ ∑ n∈range e,(1-prefixFraction x n)/x := sum_le_sum (fun n _=>hterm n)
    _ = ((e:ℝ)-x)/x := by rw [←sum_div,sum_sub_distrib,hsum];simp
    _ = _ := by
      unfold x
      field_simp [hP1.ne',hP2.ne',he0.ne']
      ring

end Erdos1189
