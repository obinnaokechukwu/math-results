module
public import Erdos1189.TightPrimeExchange
public import Erdos1189.PrimeInterval
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter Real Finset
open scoped Topology

/-- Quantitative harmonic error from the two stock Euler-Mascheroni
sequences, with log p (not log(p−1)) as in the paper. -/
theorem harmonic_pred_euler_error (p:ℕ) (hp:2≤p) :
    |(harmonic (p-1):ℝ)-Real.log (p:ℝ)-Real.eulerMascheroniConstant|≤1/((p:ℝ)-1) := by
  have hn:0<p-1:=by omega
  have hp1:1<(p:ℝ):=by exact_mod_cast (show 1<p by omega)
  have hc : ((p-1:ℕ):ℝ)=(p:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hlo:=Real.eulerMascheroniSeq_lt_eulerMascheroniConstant (p-1)
  have hhi:=Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' (p-1)
  unfold Real.eulerMascheroniSeq at hlo
  unfold Real.eulerMascheroniSeq' at hhi
  rw [ite_eq_right (Nat.ne_of_gt hn),hc] at hhi
  rw [hc,sub_add_cancel] at hlo
  have hlog : Real.log (p:ℝ)-Real.log ((p:ℝ)-1)≤1/((p:ℝ)-1) := by
    have hp0:0<(p:ℝ):=by linarith
    have hpm:0<(p:ℝ)-1:=by linarith
    rw [←Real.log_div hp0.ne' hpm.ne',show (p:ℝ)/((p:ℝ)-1)=1+1/((p:ℝ)-1) by field_simp;ring]
    exact Real.log_one_add_le_self (by linarith [one_div_pos.mpr hpm])
  rw [abs_le]
  constructor <;> linarith

/-- A simple uniform bound on the harmonic number at the predecessor. -/
theorem harmonic_pred_le_sqrt (p:ℕ) (hp:2≤p) :
    (harmonic (p-1):ℝ)≤3*Real.sqrt (p:ℝ) := by
  have hp2:2≤(p:ℝ):=by exact_mod_cast hp
  have hp1:1≤(p:ℝ):=by linarith
  have hp0:0<(p:ℝ):=by linarith
  have hn:0<p-1:=by omega
  have h:=harmonic_le_one_add_log (p-1)
  have hc : ((p-1:ℕ):ℝ)=(p:ℝ)-1:=by rw [Nat.cast_sub (by omega),Nat.cast_one]
  rw [hc] at h
  have hlo:=Real.log_le_log (by linarith:0<(p:ℝ)-1) (show (p:ℝ)-1≤p by linarith)
  have hs:1≤Real.sqrt (p:ℝ):=by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hp1
  have hLog:=Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp0)
  rw [Real.log_sqrt hp0.le] at hLog
  linarith

noncomputable def tightPrimeTail (p:ℕ) : ℝ := if 2≤p then (firstDigitCostRate p:ℝ) else 0

theorem tightPrimeTail_nonneg (p:ℕ) : 0≤tightPrimeTail p := by
  unfold tightPrimeTail
  split_ifs with h
  · exact_mod_cast firstDigitCostRate_nonneg h
  · exact le_rfl

theorem tightPrimeTail_bound (p:ℕ) : tightPrimeTail p≤6*((p:ℝ)^(3/2:ℝ))⁻¹ := by
  by_cases hp:2≤p
  · rw [tightPrimeTail,ite_eq_left hp]
    unfold firstDigitCostRate
    rw [Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_natCast,Rat.cast_one]
    have hp2:(2:ℝ)≤p:=by exact_mod_cast hp
    have hp0:0<(p:ℝ):=by linarith
    have hden : (p:ℝ)^2/2≤(p:ℝ)*((p:ℝ)-1):=by nlinarith
    have hden0:0<(p:ℝ)^2/2:=by positivity
    calc
      _≤(3*Real.sqrt (p:ℝ))/((p:ℝ)*((p:ℝ)-1)):=
        div_le_div_of_nonneg_right (harmonic_pred_le_sqrt p hp) (mul_nonneg hp0.le (by linarith))
      _≤(3*Real.sqrt (p:ℝ))/((p:ℝ)^2/2):=
        div_le_div_of_nonneg_left (by positivity) hden0 hden
      _=6*((p:ℝ)^(3/2:ℝ))⁻¹:=by
        have he : (p:ℝ)^(3/2:ℝ)*Real.sqrt (p:ℝ)=(p:ℝ)^2 := by
          rw [Real.sqrt_eq_rpow,←Real.rpow_add hp0]
          norm_num [Real.rpow_natCast]
        field_simp [hp0.ne',(Real.rpow_pos_of_pos hp0 _).ne']
        nlinarith [he]
  · rw [tightPrimeTail,ite_eq_right hp]
    positivity

theorem tightPrimeTail_summable : Summable tightPrimeTail := by
  have h : Summable (fun p:ℕ=>6*((p:ℝ)^(3/2:ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1:ℝ)<3/2)).mul_left 6
  exact h.of_nonneg_of_le tightPrimeTail_nonneg tightPrimeTail_bound

/-- Any finite subset of large primes has a vanishing higher-digit charge,
uniformly in the selected period. -/
theorem tightPrimeTail_eventually_small (ε:ℝ) (he:0<ε) :
    ∃ M:ℕ,∀ P:Finset ℕ,(∀ p∈P,M<p)→(∑ p∈P,tightPrimeTail p)≤ε := by
  obtain ⟨A,hA⟩:=eventually_atTop.mp ((tendsto_order.mp (tendsto_tsum_compl_atTop_zero tightPrimeTail)).2 ε he)
  refine ⟨A.sup id,?_⟩
  intro P hP
  have hle : (∑ p∈P,tightPrimeTail p)≤∑' p : {p:ℕ // p∉A},tightPrimeTail p.val := by
    let f : P → {p:ℕ // p∉A} := fun p=>⟨p.val,fun hp=>(not_lt_of_ge (Finset.le_sup (f:=id) hp)) (hP p.val p.property)⟩
    have hf : Function.Injective f := fun a b h=>Subtype.ext (congrArg (fun x : {p:ℕ // p∉A}=>x.val) h)
    rw [←Finset.sum_attach P tightPrimeTail]
    calc
      _=∑ p∈Finset.univ.image f,tightPrimeTail p.val:=by rw [Finset.sum_image (fun a _ b _ h=>hf h)];rfl
      _≤_:=Summable.sum_le_tsum _ (fun p _=>tightPrimeTail_nonneg p.val) (tightPrimeTail_summable.subtype _)
  exact hle.trans (hA A le_rfl).le

end Erdos1189
