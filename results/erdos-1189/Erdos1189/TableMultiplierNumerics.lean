module
public import Erdos1189.MainOptionalEnvironment
public import Erdos1189.ScaledDivisorSupply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter

/-- Any fixed power below sqrt x is eventually smaller than the
actual base divisor supply through sqrt x. -/
theorem base_divisor_dominates_power (δ a:ℝ)
    (hδ:0<δ) (hδ':δ ≤ 1/4) (ha:a<1/2) :
    ∀ᶠ z:ℝ in atTop,z^a ≤ (boundedBaseDivisors ⌊z^δ⌋₊ ⌊z^(1/2:ℝ)⌋₊).card := by
  obtain ⟨c,hc,hSupply⟩:=divisor_supply_eventually δ hδ hδ'
  have hgap:0<(1/2:ℝ)-a:=by linarith
  have hlarge:∀ᶠ z:ℝ in atTop,1/c ≤ z^(1/2-a):=
    (tendsto_rpow_atTop hgap).eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop (1:ℝ),hSupply,hlarge] with z hz hSupply hlarge
  have hz0:0<z:=by linarith
  have h:1 ≤ c * z^(1/2-a):=by
    have hh:1 ≤ z^(1/2-a) * c:=(div_le_iff₀ hc).mp hlarge
    simpa [mul_comm] using hh
  have hh:=mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hz0.le a)
  have he:c * z^(1/2-a) * z^a=c * z^(1/2:ℝ):=by
    rw [mul_assoc,←Real.rpow_add hz0]
    congr 1
    ring
  rw [he] at hh
  exact (by simpa using hh : z^a ≤ c * z^(1/2:ℝ)).trans hSupply

/-- The root has enough individual rows for all genuine maximal
power inspections and the optional endpoint: its x^(2δ) lower
bound beats both the small-prime endpoint and a logarithmic
number of switches. -/
theorem root_inspection_room_eventually (δ K:ℝ) (hδ:0<δ) (hK:0 ≤ K) :
    ∀ᶠ z:ℝ in atTop,∀ r b:ℕ,z^(2 * δ) ≤ (r:ℝ) → (b:ℝ) ≤ K * Real.log z →
      ⌊z^δ⌋₊+1 ≤ r-b := by
  let c:ℝ:=1/(2 * (K+1))
  have hc:0<c:=by dsimp [c];positivity
  have hsmall:∀ᶠ z:ℝ in atTop,‖Real.log z‖ ≤ c * ‖z^δ‖:=
    (isLittleO_log_rpow_atTop hδ).bound hc
  have hbig:∀ᶠ z:ℝ in atTop,2 ≤ z^δ:=(tendsto_rpow_atTop hδ).eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop (1:ℝ),hsmall,hbig] with z hz hsmall hbig r b hr hb
  have hz0:0<z:=by linarith
  have hlog:0<Real.log z:=Real.log_pos hz
  have hpow:0<z^δ:=Real.rpow_pos_of_pos hz0 _
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hlog,abs_of_pos hpow] at hsmall
  have hcK:K * c ≤ 1/2:=by dsimp [c]; rw [mul_one_div]; apply (div_le_iff₀ (by positivity : 0<2 * (K+1))).mpr; linarith
  have hlogK:K * Real.log z ≤ z^δ/2:=by
    have h1:=mul_le_mul_of_nonneg_left hsmall hK
    have h2:=mul_le_mul_of_nonneg_right hcK hpow.le
    calc
      _  ≤  K * (c * z^δ):=h1
      _ = K * c * z^δ:=by ring
      _  ≤  (1/2:ℝ) * z^δ:=h2
      _ = z^δ/2:=by ring
  have hsq:z^(2 * δ)=(z^δ)^2:=by rw [←Real.rpow_mul_natCast hz0.le];congr 1;push_cast;ring
  rw [hsq] at hr
  have hi: (⌊z^δ⌋₊:ℝ) ≤ z^δ:=Nat.floor_le hpow.le
  have h2: (⌊z^δ⌋₊:ℝ)+1+b ≤ r:=by
    have hquad:=mul_nonneg (sub_nonneg.mpr (by linarith : 2 ≤ z^δ)) (show 0 ≤ z^δ by positivity)
    nlinarith only [hr,hb,hlogK,hi,hbig,hquad]
  have hn:⌊z^δ⌋₊+1+b ≤ r:=by exact_mod_cast h2
  omega

/-- Common physical multiplier capacity for all nonpattern control
rows, as well as all root/code/switch products. The only input
exponent gaps are the strict numerical inequalities in §5/§8. -/
theorem table_control_numerics_eventually (δ η μ K:ℝ)
    (hδ:0<δ) (_hη:0<η) (hμ:0<μ) (hK:0 ≤ K)
    (hδsmall:3 * δ<η/3) (hμsmall:2 * μ<4 * η/3) (hηsmall:η<1/20) :
    ∀ᶠ z:ℝ in atTop,
      let Y:=⌊z^δ⌋₊
      let X:=⌊z^(1/2:ℝ)⌋₊
      let V:=⌊z^(2 * μ)⌋₊
      let x:=⌊z⌋₊
      (∀ r b:ℕ,z^(2 * δ) ≤ (r:ℝ) → (r:ℝ) ≤ z^(3 * δ) → (b:ℝ) ≤ K * Real.log z →
        Y+1 ≤ r-b ∧ r-b ≤ (boundedBaseDivisors Y X).card) ∧
      (∀ n:ℕ,(n:ℝ) ≤ z^(3 * δ) → n ≤ (boundedBaseDivisors Y X).card ∧ n ≤ X) ∧
      (∀ n:ℕ,(n:ℝ) ≤ z^(1/2-η/3) → n ≤ (boundedBaseDivisors Y X).card) ∧
      (∀ n:ℕ,(n:ℝ) ≤ z^(1/2-η) → n ≤ (boundedBaseDivisors Y X).card) ∧
      (∀ n:ℕ,(n:ℝ) ≤ z^μ → n ≤ (boundedBaseDivisors Y V).card) ∧
      (∀ r t:ℕ,(r:ℝ) ≤ z^(3 * δ) → (t:ℝ) ≤ z^(1/2-η/3) → r * t ≤ X) ∧
      (∀ s p:ℕ,(s:ℝ) ≤ z^(3 * δ) → (p:ℝ) ≤ z^(1/2-η) → s * p ≤ X) ∧
      (∀ t p:ℕ,(t:ℝ) ≤ z^(1/2-η/3) → (p:ℝ) ≤ z^(1/2-η) → t * p * V ≤ x) := by
  have hδ':δ ≤ 1/4:=by linarith
  have hA:=base_divisor_dominates_power δ (3 * δ) hδ hδ' (by linarith)
  have hT:=base_divisor_dominates_power δ (1/2-η/3) hδ hδ' (by linarith)
  have hP:=base_divisor_dominates_power δ (1/2-η) hδ hδ' (by linarith)
  have hV:=switch_multiplier_supply δ μ hδ hμ
  have hR:=root_inspection_room_eventually δ K hδ hK
  filter_upwards [eventually_gt_atTop (1:ℝ),hA,hT,hP,hV,hR] with z hz hA hT hP hV hR
  have hz0:0<z:=by linarith
  let Y:=⌊z^δ⌋₊
  let X:=⌊z^(1/2:ℝ)⌋₊
  let V:=⌊z^(2 * μ)⌋₊
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · intro r b hr hr' hb
    exact ⟨hR r b hr hb,(Nat.sub_le _ _).trans (by exact_mod_cast hr'.trans hA)⟩
  · intro n hn
    exact ⟨by exact_mod_cast hn.trans hA,
      Nat.le_floor (hn.trans (Real.rpow_le_rpow_of_exponent_le hz.le (by linarith)))⟩
  · intro n hn
    exact_mod_cast hn.trans hT
  · intro n hn
    exact_mod_cast hn.trans hP
  · intro n hn
    exact (Nat.le_floor hn).trans ((Nat.floor_le_ceil _).trans hV)
  · intro r t hr ht
    apply Nat.le_floor
    rw [Nat.cast_mul]
    calc
      _  ≤  z^(3 * δ) * z^(1/2-η/3):=mul_le_mul hr ht (Nat.cast_nonneg _) (Real.rpow_nonneg hz0.le _)
      _ = z^(3 * δ+(1/2-η/3)):=(Real.rpow_add hz0 _ _).symm
      _  ≤  z^(1/2:ℝ):=Real.rpow_le_rpow_of_exponent_le hz.le (by linarith)
  · intro s p hs hp
    apply Nat.le_floor
    rw [Nat.cast_mul]
    calc
      _  ≤  z^(3 * δ) * z^(1/2-η):=mul_le_mul hs hp (Nat.cast_nonneg _) (Real.rpow_nonneg hz0.le _)
      _ = z^(3 * δ+(1/2-η)):=(Real.rpow_add hz0 _ _).symm
      _  ≤  z^(1/2:ℝ):=Real.rpow_le_rpow_of_exponent_le hz.le (by linarith)
  · intro t p ht hp
    apply Nat.le_floor
    rw [Nat.cast_mul,Nat.cast_mul]
    have hV':(V:ℝ) ≤ z^(2 * μ):=Nat.floor_le (Real.rpow_nonneg hz0.le _)
    calc
      _  ≤  (z^(1/2-η/3) * z^(1/2-η)) * z^(2 * μ):=
        mul_le_mul (mul_le_mul ht hp (Nat.cast_nonneg _) (Real.rpow_nonneg hz0.le _))
          hV' (Nat.cast_nonneg _) (mul_nonneg (Real.rpow_nonneg hz0.le _) (Real.rpow_nonneg hz0.le _))
      _ = z^((1/2-η/3)+(1/2-η)+2 * μ):=by rw [←Real.rpow_add hz0,←Real.rpow_add hz0]
      _  ≤  z^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le hz.le (by linarith)
      _ = z:=Real.rpow_one _

end Erdos1189
