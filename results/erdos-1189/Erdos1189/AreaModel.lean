module
public import Erdos1189.AreaGreedy
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset MeasureTheory intervalIntegral
open scoped BigOperators

/-- Literal manuscript segments indexed by prime p≥5 and positive digit j. -/
def AreaSegment := {q:ℕ×ℕ // q.1.Prime ∧ 5≤q.1 ∧ 0<q.2}

noncomputable def areaSegmentCost (q:AreaSegment) : ℝ := (q.val.1:ℝ)-1
noncomputable def areaSegmentGain (q:AreaSegment) : ℝ := segmentGain q.val.2

theorem areaSegmentCost_ge (q:AreaSegment) : 4≤areaSegmentCost q := by
  have h : (5:ℝ)≤(q.val.1:ℝ):=by exact_mod_cast q.property.2.1
  unfold areaSegmentCost
  linarith

theorem areaSegmentGain_pos (q:AreaSegment) : 0<areaSegmentGain q :=
  segmentGain_pos q.property.2.2

theorem areaSegmentGain_le_one (q:AreaSegment) : areaSegmentGain q≤1 := by
  have h:1≤(q.val.2:ℝ):=by exact_mod_cast q.property.2.2
  calc
    _ ≤ 1/(q.val.2:ℝ) := (segmentGain_bounds q.property.2.2).2
    _ ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simpa using h)

/-- Every positive slope threshold has only finitely many eligible actual
prime/digit segments. We use the equivalent T*gain≥cost formulation. -/
theorem slopeSet_finite (T:ℝ) :
    {q:AreaSegment | areaSegmentCost q≤T*areaSegmentGain q}.Finite := by
  have hf :
      ((Set.Icc 0 ⌈T+1⌉₊ : Set ℕ) ×ˢ (Set.Icc 0 ⌈T⌉₊ : Set ℕ)).Finite :=
    (Set.finite_Icc 0 _).prod (Set.finite_Icc 0 _)
  let e:AreaSegment ↪ ℕ×ℕ := ⟨Subtype.val,Subtype.val_injective⟩
  apply (hf.preimage_embedding e).subset
  intro q hq
  change areaSegmentCost q≤T*areaSegmentGain q at hq
  have hC:=areaSegmentCost_ge q
  have hG:=areaSegmentGain_pos q
  have hT:0<T:=by
    by_contra h
    have hh:=mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hG.le
    linarith
  have hp : (q.val.1:ℝ)≤T+1 := by
    have h := mul_le_mul_of_nonneg_left (areaSegmentGain_le_one q) hT.le
    unfold areaSegmentCost at hq
    linarith
  have hj0:0<(q.val.2:ℝ):=by exact_mod_cast q.property.2.2
  have hj : (q.val.2:ℝ)≤T := by
    have h:=mul_le_mul_of_nonneg_left (segmentGain_bounds q.property.2.2).2 hT.le
    change T*areaSegmentGain q≤T*(1/(q.val.2:ℝ)) at h
    have h' : 4≤T/(q.val.2:ℝ) := calc
      _ ≤ areaSegmentCost q := hC
      _ ≤ T*areaSegmentGain q := hq
      _ ≤ T*(1/(q.val.2:ℝ)) := h
      _ = _ := by simp only [div_eq_mul_inv,one_mul]
    have hh:4*(q.val.2:ℝ)≤T:=(le_div_iff₀ hj0).mp h'
    linarith
  change q.val∈(Set.Icc 0 ⌈T+1⌉₊ : Set ℕ) ×ˢ (Set.Icc 0 ⌈T⌉₊ : Set ℕ)
  exact ⟨⟨Nat.zero_le _,by exact_mod_cast hp.trans (Nat.le_ceil _)⟩,
         ⟨Nat.zero_le _,by exact_mod_cast hj.trans (Nat.le_ceil _)⟩⟩

noncomputable def slopeRoster (T:ℝ) : Finset AreaSegment := (slopeSet_finite T).toFinset

theorem mem_slopeRoster (T:ℝ) (q:AreaSegment) :
    q∈slopeRoster T ↔ areaSegmentCost q≤T*areaSegmentGain q := by
  simp [slopeRoster]

noncomputable def areaThresholdCost (T:ℝ) : ℝ := ∑ q∈slopeRoster T,areaSegmentCost q
noncomputable def areaThresholdValue (T:ℝ) : ℝ := ∑ q∈slopeRoster T,areaSegmentGain q

/-- The set of heights of actual finite fractional allocations. The
fraction attached to a segment is in [0,1]; no ordering assumption is
imposed here. For nonnegative s the budget is exactly s. -/
def areaHeights (s:ℝ) : Set ℝ :=
  {h | ∃ U:Finset AreaSegment,∃ x:AreaSegment→ℝ,
    (∀ q∈U,0≤x q∧x q≤1) ∧
    (∑ q∈U,areaSegmentCost q*x q)≤max s 0 ∧
    h=∑ q∈U,areaSegmentGain q*x q}

noncomputable def areaHeight (s:ℝ) : ℝ := sSup (areaHeights s)

theorem areaHeights_nonempty (s:ℝ) : (areaHeights s).Nonempty := by
  refine ⟨0,∅,fun _=>0,by simp,?_⟩
  simp

theorem areaHeights_le_budget {s h:ℝ} : h∈areaHeights s → h≤max s 0 := by
  rintro ⟨U,x,hx,hcost,rfl⟩
  apply le_trans _ hcost
  apply sum_le_sum
  intro q hq
  have hc := areaSegmentCost_ge q
  have hg := areaSegmentGain_le_one q
  exact mul_le_mul_of_nonneg_right (by linarith) (hx q hq).1

theorem areaHeights_bddAbove (s:ℝ) : BddAbove (areaHeights s) :=
  ⟨max s 0,fun _ h=>areaHeights_le_budget h⟩

theorem areaHeight_nonneg (s:ℝ) : 0≤areaHeight s := by
  apply le_csSup (areaHeights_bddAbove s)
  refine ⟨∅,fun _=>0,by simp,?_⟩
  simp

theorem areaHeight_le (s:ℝ) : areaHeight s≤max s 0 :=
  csSup_le (areaHeights_nonempty s) (fun _ h=>areaHeights_le_budget h)

theorem areaHeight_mono : Monotone areaHeight := by
  intro s t hst
  apply csSup_le_csSup (areaHeights_bddAbove t) (areaHeights_nonempty s)
  rintro h ⟨U,x,hx,hcost,he⟩
  exact ⟨U,x,hx,hcost.trans (max_le_max hst le_rfl),he⟩

/-- Area under the variational height. Its true greedy threshold values
are identified below. -/
noncomputable def primeArea (s:ℝ) : ℝ := ∫ u in 0..s,areaHeight u

theorem areaThresholdCost_nonneg (T:ℝ) : 0≤areaThresholdCost T :=
  sum_nonneg fun q _ => by linarith [areaSegmentCost_ge q]

/-- At the cost of all slopes at least 1/T the height is exactly their
literal total gain. This identifies the infinite variational definition
with the genuine finite greedy prefixes, without supplying a fake order. -/
theorem areaHeight_threshold {T:ℝ} (hT:0<T) :
    areaHeight (areaThresholdCost T)=areaThresholdValue T := by
  classical
  let V:=slopeRoster T
  have hCost:=areaThresholdCost_nonneg T
  have hy : areaThresholdValue T∈areaHeights (areaThresholdCost T) := by
    refine ⟨V,fun _=>1,fun _ _=>by norm_num,?_,?_⟩
    · simp [areaThresholdCost,V]
    · simp [areaThresholdValue,V]
  apply le_antisymm _ (le_csSup (areaHeights_bddAbove _) hy)
  apply csSup_le (areaHeights_nonempty _)
  rintro h ⟨U,x,hx,hBudget,rfl⟩
  let W:=U∪V
  let X:AreaSegment→ℝ:=fun q=>if q∈U then x q else 0
  let Y:AreaSegment→ℝ:=fun q=>if q∈V then 1 else 0
  have hSumX (f:AreaSegment→ℝ) : (∑ q∈W,f q*X q)=∑ q∈U,f q*x q := by
    have he:W.filter (fun q=>q∈U)=U := by ext q; simp [W]
    simp only [X,mul_ite,mul_zero,←sum_filter,he]
  have hSumY (f:AreaSegment→ℝ) : (∑ q∈W,f q*Y q)=∑ q∈V,f q := by
    have he:W.filter (fun q=>q∈V)=V := by ext q; simp [W]
    simp only [Y,mul_ite,mul_one,mul_zero,←sum_filter,he]
  have hX0 : ∀ q∈W,0≤X q := by intro q hq;unfold X;split_ifs with h;exact (hx q h).1;rfl
  have hX1 : ∀ q∈W,X q≤1 := by intro q hq;unfold X;split_ifs with h;exact (hx q h).2;norm_num
  have hhigh : ∀ q∈W,(1/T)*areaSegmentCost q<areaSegmentGain q→Y q=1 := by
    intro q hq h
    have hv:q∈V:=by
      apply (mem_slopeRoster T q).mpr
      rw [one_div,mul_comm T⁻¹,←div_eq_mul_inv] at h
      exact ((div_lt_iff₀ hT).mp h).le.trans_eq (mul_comm _ _)
    simp [Y,hv]
  have hlow : ∀ q∈W,areaSegmentGain q<(1/T)*areaSegmentCost q→Y q=0 := by
    intro q hq h
    have hn:q∉V:=by
      intro hv
      have h' := (mem_slopeRoster T q).mp hv
      rw [one_div,mul_comm T⁻¹,←div_eq_mul_inv] at h
      have hh := (lt_div_iff₀ hT).mp h
      rw [mul_comm] at hh
      exact (not_lt_of_ge h') hh
    simp [Y,hn]
  have hB:(∑ q∈W,areaSegmentCost q*X q)≤∑ q∈W,areaSegmentCost q*Y q:=by
    rw [hSumX,hSumY]
    rw [max_eq_left hCost] at hBudget
    exact hBudget
  have h := fractional_threshold_optimal W areaSegmentCost areaSegmentGain X Y (1/T)
    (by positivity) hX0 hX1 hhigh hlow hB
  rw [hSumX,hSumY] at h
  exact h

end Erdos1189
