module

public import DoubleCritical.GeneralProbabilityEnvelope
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! Eventual scalar bounds for every sufficiently large dimension, not just
a subsequence divisible by eight. All graph dimensions remain unchanged. -/

@[expose] public section
namespace DoubleCritical.ExplicitGrowth

open scoped BigOperators

theorem eventual_poly_margin (C k : ℕ) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀≤d → C*d^k≤2^(d/8) := by
  let R := C+4*k+4
  refine ⟨8*2^R,?_⟩
  intro d hd
  let n := d/8
  let r := n.log2
  have hNR : 2^R≤n := by dsimp [n]; omega
  have hpos : 0<(2:ℕ)^R := Nat.pow_pos (by decide)
  have hn : n≠0 := by omega
  have hrR : R≤r := (Nat.le_log2 hn).mpr hNR
  have hr : 4≤r := by dsimp [R] at hrR; omega
  have hrpow : 2^r≤n := Nat.log2_self_le hn
  have hnlt : n<2^(r+1) := Nat.lt_log2_self
  have hd0 : d≤8*2^(r+1) := by dsimp [n] at hnlt; omega
  have hd1 : d≤2^(r+4) := by
    calc
      d ≤ 8*2^(r+1) := hd0
      _ = 2^(r+4) := by
        rw [show (8:ℕ)=2^3 from rfl,←pow_add]
        exact congrArg (fun a : ℕ=>2^a) (by omega)
  have hC : C+4*k≤r := by dsimp [R] at hrR; omega
  have hk : k+1≤r := by dsimp [R] at hrR; omega
  have hexp : C+(r+4)*k≤r*r := by
    calc
      _ = C+4*k+r*k := by ring
      _ ≤ r+r*k := Nat.add_le_add_right hC _
      _ = r*(k+1) := by ring
      _ ≤ r*r := Nat.mul_le_mul_left _ hk
  calc
    C*d^k ≤ (2:ℕ)^C*(2^(r+4))^k :=
      Nat.mul_le_mul (nat_le_two_pow C) (Nat.pow_le_pow_left hd1 _)
    _ = 2^(C+(r+4)*k) := by rw [←pow_mul,←pow_add]
    _ ≤ 2^(r*r) := Nat.pow_le_pow_right (by decide) hexp
    _ ≤ 2^(2^r) := Nat.pow_le_pow_right (by decide) (square_le_two_pow r hr)
    _ ≤ 2^n := Nat.pow_le_pow_right (by decide) hrpow
    _ = 2^(d/8) := rfl

theorem eventual_root_parameter_margin (h : ℕ) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀≤d →
      204+h≤d ∧ mGeneral d≤2^(d/8) ∧ PGeneral d≤2^(d/8) := by
  obtain ⟨d₀,H⟩ := eventual_poly_margin polyEnvelope 7
  refine ⟨max d₀ (204+h),?_⟩
  intro d hd
  have hlo : 204+h≤d := (le_max_right _ _).trans hd
  have hd1 : 1≤d := by omega
  have hdom := H d ((le_max_left _ _).trans hd)
  have hm : polyM*d^5≤polyEnvelope*d^7 :=
    Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hd1 (by decide))
  have hP : polyP*d^6≤polyEnvelope*d^7 :=
    Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hd1 (by decide))
  exact ⟨hlo,((general_m_bound d hd1).trans hm).trans hdom,
    ((general_P_bound d hd1).trans hP).trans hdom⟩

structure RootTailCertificate (d h : ℕ) : Prop where
  lower : 204+h≤d
  phaseBound : PGeneral d≤2^(d/8)
  recognitionBound : 16*nGeneral d*sGeneral d*PGeneral d*(mGeneral d*PGeneral d)^32<(2*pGeneral d)^32
  diffuseBound : 16*nGeneral d^200*(200*PGeneral d)^640<(2*pGeneral d)^640
  missingBound : ∀ K : ℕ,(PGeneral d:ℝ)*(∑ u∈Finset.range K,
    ((generalBracketNum d:ℝ)/(generalBracketDen d h:ℝ))^(u+1))<(1:ℝ)/16

set_option exponentiation.threshold 640 in
theorem eventual_root_tail_certificate (h : ℕ) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀≤d → RootTailCertificate d h := by
  obtain ⟨d₀,H⟩ := eventual_root_parameter_margin h
  refine ⟨d₀,?_⟩
  intro d hd
  obtain ⟨hlo,hm,hP⟩ := H d hd
  have h8 : 8≤d := by omega
  have h128 : 128≤d := by omega
  refine ⟨hlo,hP,?_,?_,?_⟩
  · exact general_bound10 d h8 hm hP
  · exact general_bound11 d h128 hm hP
  · intro K
    exact general_geometric_bound13 d h K hlo hP

end DoubleCritical.ExplicitGrowth
