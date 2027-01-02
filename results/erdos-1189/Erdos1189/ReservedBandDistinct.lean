module
public import Erdos1189.ReservedBandChain
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open Filter

/-- A fixed finite set of prohibited exponents, including the control
scales, can be excluded while preserving every strict growth inequality. -/
private theorem reserved_chain_avoiding_of_bound (F:Finset ℝ) (N:ℕ) (a:ℝ)
    (ha:0<a) (ha2:a<1/2) (hN:1/4<(3/2:ℝ)^N*a) :
    ∃ L:List ℝ,ValidReservedChain a L ∧ ∀ d∈L,d∉F := by
  induction N generalizing a with
  | zero =>
    refine ⟨[],⟨by simpa using hN,ha2⟩,by simp⟩
  | succ N ih=>
    by_cases he:(1/4:ℝ)<a
    · exact ⟨[],⟨he,ha2⟩,by simp⟩
    · obtain ⟨b,hb,hbF⟩:=
        (Set.Ioo_infinite (show (3/2:ℝ)*a<2*a by linarith)).exists_notMem_finset F
      have hab:a<b:=by linarith [hb.1]
      have hb0:0<b:=ha.trans hab
      have hb2:b<1/2:=by linarith [hb.2]
      have hh:1/4<(3/2:ℝ)^N*b:=by
        rw [pow_succ] at hN
        have hup:=mul_le_mul_of_nonneg_left hb.1.le (by positivity : 0≤(3/2:ℝ)^N)
        exact hN.trans_le (by simpa only [mul_assoc] using hup)
      obtain ⟨L,hL,hLF⟩:=ih b hb0 hb2 hh
      exact ⟨b::L,⟨hab,hb.2,hL⟩,by
        intro d hd
        rcases List.mem_cons.mp hd with he|he
        · exact he.symm ▸ hbF
        · exact hLF d he⟩

theorem reserved_chain_avoiding_exists (F:Finset ℝ) (δ:ℝ) (hδ:0<δ) (hδ':δ<1/4) :
    ∃ L:List ℝ,ValidReservedChain δ L ∧ ∀ d∈L,d∉F := by
  have ht:=tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<3/2 by norm_num)
  obtain ⟨N,hN⟩:= (ht.eventually_gt_atTop (1/(4*δ))).exists
  have hN':1/4<(3/2:ℝ)^N*δ:=by
    have h:=(div_lt_iff₀ (by positivity : 0<4*δ)).mp hN
    linarith
  exact reserved_chain_avoiding_of_bound F N δ hδ (by linarith) hN'

/-- Distinct power scales are eventually separated by a factor 2. -/
theorem power_band_separation {a b:ℝ} (hab:a<b) :
    ∀ᶠ x:ℝ in atTop,x^a<x^b/2 := by
  have hp:∀ᶠ x:ℝ in atTop,2<x^(b-a):=
    (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_gt_atTop _
  filter_upwards [eventually_gt_atTop (1:ℝ),hp] with x hx hp
  have hx0:0<x:=by linarith
  have hs:0<x^a:=Real.rpow_pos_of_pos hx0 _
  have h:=mul_lt_mul_of_pos_left hp hs
  have hprod:x^a*x^(b-a)=x^b:=by rw [←Real.rpow_add hx0];congr 1;ring
  rw [hprod] at h
  linarith

/-- The final endpoint dominates twice every fixed smaller power. -/
theorem final_band_separation {a:ℝ} (ha:a<1/2) :
    ∀ᶠ x:ℝ in atTop,x^a<finalBandEndpoint x/2 := by
  let e:=1-2*a
  have he:0<e:=by dsimp [e];linarith
  have hsmall:∀ᶠ x:ℝ in atTop, ‖Real.log x‖≤(1/8:ℝ)*‖x^e‖:=
    (isLittleO_log_rpow_atTop he).bound (by norm_num)
  filter_upwards [eventually_gt_atTop (1:ℝ),hsmall] with x hx hsmall
  have hx0:0<x:=by linarith
  have hl:0<Real.log x:=Real.log_pos hx
  have hp:0<x^e:=Real.rpow_pos_of_pos hx0 _
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hl,abs_of_pos hp] at hsmall
  have hbig:4*Real.log x<x^e:=by linarith
  have hpow:0<x^(2*a):=Real.rpow_pos_of_pos hx0 _
  have hh:=mul_lt_mul_of_pos_left hbig hpow
  have hpr:x^(2*a)*x^e=x:=by rw [←Real.rpow_add hx0];dsimp [e];ring_nf;norm_num
  rw [hpr] at hh
  have hsq:(2*x^a)^2<x/Real.log x:=by
    apply (lt_div_iff₀ hl).mpr
    have heq:(x^a)^2=x^(2*a):=by
      rw [←Real.rpow_mul_natCast hx0.le];congr 1;push_cast;ring
    rw [mul_pow,heq]
    nlinarith only [hh]
  have hfinal:2*x^a<finalBandEndpoint x:=Real.lt_sqrt_of_sq_lt hsq
  linarith

/-- Every reserved prime occurs once, and is strictly above the
previous endpoint. This is a true property of the selected prime
roster, not an assumption on an abstract family of costs. -/
theorem reserved_labels_separated_eventually (a:ℝ) (L:List ℝ)
    (ha:0<a) (hL:ValidReservedChain a L) :
    ∀ᶠ x:ℝ in atTop,
      (reservedPrimeLabels x L).Nodup ∧
        ∀ p∈reservedPrimeLabels x L,x^a<(p:ℝ) := by
  induction L generalizing a with
  | nil =>
    obtain ⟨ha1,ha2⟩:=hL
    filter_upwards [final_band_separation ha2] with x hx
    refine ⟨Finset.sort_nodup _ _,?_⟩
    intro p hp
    have hm:p∈optionalBand (finalBandEndpoint x):=(Finset.mem_sort _).mp hp
    exact hx.trans ((primeListInterval_mem
      (by dsimp [finalBandEndpoint];positivity) (Real.sqrt_nonneg _)).mp hm).2.1
  | cons d ds ih =>
    obtain ⟨had,hd2,hds⟩:=hL
    have hd:0<d:=ha.trans had
    filter_upwards [eventually_gt_atTop (1:ℝ),power_band_separation had,ih d hd hds] with x hx hsep htail
    have hx0:0<x:=by linarith
    have hhead:∀ p∈(optionalBand (x^d)).sort,x^d/2<(p:ℝ) ∧ (p:ℝ)≤x^d:=by
      intro p hp
      exact ((primeListInterval_mem (by positivity) (Real.rpow_nonneg hx0.le _)).mp
        ((Finset.mem_sort _).mp hp)).2
    change ((optionalBand (x^d)).sort++reservedPrimeLabels x ds).Nodup ∧ _
    constructor
    · apply List.Nodup.append (Finset.sort_nodup _ _) htail.1
      intro p hp hpt
      exact (not_lt_of_ge (hhead p hp).2) (htail.2 p hpt)
    · intro p hp
      rcases List.mem_append.mp hp with hp|hp
      · exact hsep.trans (hhead p hp).1
      · exact (Real.rpow_le_rpow_of_exponent_le hx.le had.le).trans_lt (htail.2 p hp)

/-- Distinctness of all selected odd-prime and reserved-prime labels.
The binary extra levels are separate coordinates at prime 2. -/
theorem all_optional_odd_labels_nodup_eventually (δ:ℝ) (L:List ℝ)
    (hδ:0<δ) (hL:ValidReservedChain δ L) :
    ∀ᶠ x:ℝ in atTop,
      ((oddPrimeExtras ⌊x^δ⌋₊).sort++reservedPrimeLabels x L).Nodup := by
  filter_upwards [eventually_gt_atTop (1:ℝ),reserved_labels_separated_eventually δ L hδ hL] with x hx hr
  apply List.Nodup.append (Finset.sort_nodup _ _) hr.1
  intro p hp hpr
  have hpY:p≤⌊x^δ⌋₊:=(Nat.mem_primesLE.mp
    (Finset.mem_erase.mp ((Finset.mem_sort _).mp hp)).2).1
  have hpY':(p:ℝ)≤(⌊x^δ⌋₊:ℝ):=by exact_mod_cast hpY
  have hlow:0≤x^δ:=Real.rpow_nonneg (by linarith) _
  exact (not_lt_of_ge (hpY'.trans (Nat.floor_le hlow))) (hr.2 p hpr)

end Erdos1189
