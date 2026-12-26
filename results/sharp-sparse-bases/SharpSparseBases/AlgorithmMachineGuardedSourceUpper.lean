module
public import SharpSparseBases.AlgorithmSourceUpper
public import SharpSparseBases.AlgorithmMachineAdaptiveAllInput
import Mathlib.Tactic
@[expose] public section
open Filter Topology
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic.Parameters
variable {d:ℕ} (P:Parameters d)
theorem fixed_m_scale (Amax:ℕ→ℝ) (H:P.FixedRange Amax):LogScale P.N P.m (1/(d+2:ℕ)):=by
  have hw (i:Fin (d+1)):LogScale P.N (P.W i) 0:=
    LogScale.squeeze H.N_top (LogScale.const H.N_top zero_lt_one) H.max_scale
      ((H.W_range i).mono fun _ h=>h.1) ((H.W_range i).mono fun _ h=>h.2)
  have hp:LogScale P.N P.Pi 0:=by
    change LogScale P.N (fun n=>∏ i,P.W i n) 0
    simpa using LogScale.prod H.N_top (Finset.univ:Finset (Fin (d+1))) P.W (fun _=>0) (fun i _=>hw i)
  exact ⟨H.m_pos,log_m_div_L (d+2) (by omega) P.N P.m P.Pi H.N_top H.m_pos hp.1 hp.2 H.J_small⟩
theorem fixed_guard (Amax:ℕ→ℝ) (H:P.FixedRange Amax):
    ∀ᶠ n in atTop,P.N n≤P.m n^(2*(d+2)):=by
  have h:=((P.fixed_m_scale Amax H).pow (2*(d+2))).div (LogScale.self H.N_top)
  have he:((2*(d+2):ℕ):ℝ)*(1/(d+2:ℕ))-1=1:=by
    push_cast
    field_simp
    ring
  rw [he] at h
  have ht:=h.to_atTop H.N_top zero_lt_one
  filter_upwards [ht.eventually_ge_atTop 1,H.N_top.eventually_gt_atTop 0] with n hn hN
  exact (one_le_div hN).mp hn

end SharpSparseBases.WeightedAsymptotic.Parameters

namespace SharpSparseBases.Algorithm
open WeightedAsymptotic
open WeightedAsymptotic.Parameters
theorem guardedProgram_weighted_upper {d:ℕ} (P:Parameters d)
    (Amax Q Δ:ℕ→ℝ) (H:P.FixedRange Amax)
    (R N C:ℕ→ℕ) (Z:ℕ→Fin d→Type)
    [∀ n i,Fintype (Z n i)] [∀ n i,DecidableEq (Z n i)] [∀ n i,Nonempty (Z n i)]
    (order:∀ n i,List (Z n i)) (horder:∀ n i z,z∈order n i) (seed:∀n i,Z n i)
    (input:∀ n,Fin (C n)→List (GridCell (Fin (R n)) (Fin (N n)) (Z n)))
    (μ:∀ n,Fin (C n)→GridCell (Fin (R n)) (Fin (N n)) (Z n)→ℝ)
    (costMid:ℕ→Fin d→ℚ) (costLast:ℕ→ℚ)
    (hmW:∀ n i,(costMid n i:ℝ)=P.W i.castSucc n)
    (hlW:∀ n,(costLast n:ℝ)=P.W (Fin.last d) n)
    (hN:∀n,(N n:ℝ)=P.N n) (hN0:∀n,0<N n) (hm:∀n,(C n:ℝ)=P.m n)
    (hR:LogScale P.N (fun n=>(R n:ℝ)) 1) (hQ:LogScale P.N Q 0)
    (hRN:∀ᶠ n in atTop,(R n:ℝ)≤P.N n)
    (hZ:∀ᶠ n in atTop,∀i,1/(Fintype.card (Z n i):ℝ)≤Q n/P.N n)
    (hΔ:∀ᶠ n in atTop,1≤Δ n ∧ (⌈((d+2:ℕ):ℝ)^2*Δ n⌉₊:ℝ)≤Amax n)
    (hμ:∀n c,RequestMass (input n c).toFinset (μ n c))
    (hcoll:∀ᶠ n in atTop,∀c i,collisionProbability (fun j=>gridDelete j)
      (input n c).toFinset (μ n c) i≤Δ n/((R n:ℝ)*Fintype.card (GridTuple (Z n))))
    (ζ:ℝ) (hζ:0<ζ) :
    ∀ᶠ n in atTop,∃ B:GridBox (R n) (N n) (Z n),
      Binary.AdaptiveFamilyCompose.guardedRationalProgram (order n) (horder n) (seed n) (input n) (hN0 n) (costMid n) (costLast n)=some B ∧
      (∀ a,boxCovers (fun c=>(input n c).toFinset) B a) ∧
      (gridBoxCost (costMid n) (costLast n) B:ℝ)≤(1+ζ)*((d+2:ℕ):ℝ)/(d+1:ℕ)*P.m n*P.J n/P.L n :=by
  have Hguard:=P.fixed_guard Amax H
  have hprog:=sourceProgram_weighted_upper P Amax Q Δ H R N C Z order horder seed input μ costMid costLast hmW hlW hN hN0 hm hR hQ hRN hZ hΔ hμ hcoll ζ hζ
  filter_upwards [Hguard,hprog] with n hn hh
  have hs:N n≤(C n)^(2*(d+2)):=by
    rw [←hN n,←hm n] at hn
    exact_mod_cast hn
  simpa [Binary.AdaptiveFamilyCompose.guardedRationalProgram,not_lt.mpr hs] using hh
end SharpSparseBases.Algorithm
