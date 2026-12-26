module
public import SharpSparseBases.WeightedGridScale
public import SharpSparseBases.WeightedLogScale
import Mathlib.Tactic

/-! # Logarithmic size envelopes imply the actual source grid scales -/
@[expose] public section
open Filter Topology
namespace SharpSparseBases.WeightedAsymptotic

/-- The literal meaning of a logarithmic exponent yields both power envelopes. -/
theorem LogScale.eventually_power_bounds {N f : ℕ→ℝ} {a η : ℝ}
    (hN : Tendsto N atTop atTop) (hf : LogScale N f a) (hη : 0<η) :
    ∀ᶠ n in atTop, (N n)^(a-η)≤f n ∧ f n≤(N n)^(a+η) := by
  have hlo := hf.2.eventually_const_lt (show a-η<a by linarith)
  have hhi := hf.2.eventually_lt_const (show a<a+η by linarith)
  filter_upwards [hN.eventually_gt_atTop 1,hf.1,hlo,hhi] with n hn hp hl hu
  have hn0 : 0<N n := by linarith
  have hlp : 0<Real.log (N n) := Real.log_pos hn
  constructor
  · apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hn0 _) hp).mp
    rw [Real.log_rpow hn0]
    exact ((lt_div_iff₀ hlp).mp hl).le
  · apply (Real.log_le_log_iff hp (Real.rpow_pos_of_pos hn0 _)).mp
    rw [Real.log_rpow hn0]
    exact ((div_lt_iff₀ hlp).mp hu).le

noncomputable def gridBase (h : ℕ) (N : ℝ) : ℝ := N^((1:ℝ)/(100*h))

theorem gridBase_pow {N : ℝ} (h : ℕ) (hn : 0<N) (k : ℕ) :
    gridBase h N^k=N^((k:ℝ)/(100*h)) := by
  unfold gridBase
  rw [←Real.rpow_natCast,←Real.rpow_mul hn.le]
  congr 1
  ring

theorem gridBase_exact {N : ℝ} {h : ℕ} (hh : 0<h) (hn : 0<N) :
    gridBase h N^(100*h)=N := by
  rw [gridBase_pow h hn]
  have hp : (100:ℝ)*h≠0 := by positivity
  rw [Nat.cast_mul,Nat.cast_ofNat,div_self hp,Real.rpow_one]

theorem gridBase_source_ceil {N : ℝ} {h : ℕ} (hh : 0<h) (hn : 0<N) :
    gridBase h N^25=N^((1:ℝ)/(4*h)) := by
  rw [gridBase_pow h hn]
  congr 1
  have hp : (h:ℝ)≠0 := by positivity
  field_simp [hp]
  norm_num

/-- All the power envelopes used in the finite source score follow
from the exact stated logarithmic exponents. -/
theorem grid_exponent_envelopes {d : ℕ} (N T Q G : ℕ→ℝ) (B : Fin d→ℕ→ℝ)
    (hN : Tendsto N atTop atTop)
    (hT : LogScale N T (1-1/((d:ℝ)+2)))
    (hQ : LogScale N Q 0) (hG : LogScale N G 0)
    (hB : ∀ i,LogScale N (B i) (1/((d:ℝ)+2))) :
    ∀ᶠ n in atTop,
      let h := d+2
      let K := gridBase h (N n)
      (32*(8*(d+2)):ℝ)+8≤K ∧ K^(100*h)=N n ∧
      K^25=(N n)^((1:ℝ)/(4*h)) ∧
      K^(100*h-101)≤T n ∧ T n≤K^(100*h-99) ∧
      0<Q n ∧ Q n≤K ∧ 0<G n ∧ G n≤K ∧ ∀ i,K^99≤B i n := by
  let h := d+2
  let η : ℝ := 1/(100*(h:ℝ))
  have hh : 2≤h := by omega
  have hh' : 0<(h:ℝ) := by positivity
  have hc : (h:ℝ)=(d:ℝ)+2 := by simp [h]
  have hη : 0<η := by unfold η; positivity
  have hηT := hT.eventually_power_bounds hN hη
  have hηQ := hQ.eventually_power_bounds hN hη
  have hηG := hG.eventually_power_bounds hN hη
  have hηB : ∀ᶠ n in atTop,∀ i, (N n)^(1/((d:ℝ)+2)-η)≤B i n := by
    rw [Filter.eventually_all]
    intro i
    filter_upwards [(hB i).eventually_power_bounds hN hη] with n hn
    exact hn.1
  have hK : Tendsto (fun n=>gridBase h (N n)) atTop atTop := by
    unfold gridBase
    exact (tendsto_rpow_atTop hη).comp hN
  filter_upwards [hN.eventually_gt_atTop 1,hηT,hηQ,hηG,hQ.1,hG.1,hηB,
    hK.eventually_ge_atTop ((32*(8*(d+2)):ℝ)+8)] with n hn hTN hQN hGN hQp hGp hBN hKN
  dsimp only
  have hn0 : 0<N n := by linarith
  refine ⟨hKN,gridBase_exact (by omega) hn0,gridBase_source_ceil (by omega) hn0,?_,?_,hQp,?_,hGp,?_,?_⟩
  · rw [gridBase_pow h hn0]
    have heq : ((100*h-101:ℕ):ℝ)/(100*h)=1-1/((d:ℝ)+2)-η := by
      rw [Nat.cast_sub (show 101≤100*h by omega)]
      push_cast
      rw [←hc]
      unfold η
      field_simp [hh'.ne']; ring
    rw [heq]
    exact hTN.1
  · rw [gridBase_pow h hn0]
    have heq : ((100*h-99:ℕ):ℝ)/(100*h)=1-1/((d:ℝ)+2)+η := by
      rw [Nat.cast_sub (show 99≤100*h by omega)]
      push_cast
      rw [←hc]
      unfold η
      field_simp [hh'.ne']; ring
    rw [heq]
    exact hTN.2
  · simpa [gridBase,η,h] using hQN.2
  · simpa [gridBase,η,h] using hGN.2
  · intro i
    rw [gridBase_pow h hn0]
    have heq : (99:ℝ)/(100*h)=1/((d:ℝ)+2)-η := by
      rw [←hc]
      unfold η
      field_simp [hh'.ne']; ring
    norm_num only [Nat.cast_ofNat]
    rw [heq]
    exact hBN i

end SharpSparseBases.WeightedAsymptotic
