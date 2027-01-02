module
public import Erdos1189.PrimeEulerProduct
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open Finset Filter
open scoped Topology

/-- The finite rough number count is bounded by complete residue blocks
and one final block, using the genuine residue injection. -/
theorem coprime_roster_card (X P:ℕ) (hP:0<P) (T:Finset ℕ)
    (hT:∀ n∈T,n≤X∧P.Coprime n) :
    T.card≤(X/P+1)*P.totient := by
  classical
  let R:Finset ℕ:=(range P).filter (P.Coprime ·)
  let F:=T.image (fun n=>(n/P,n%P))
  have hf:Set.InjOn (fun n:ℕ=>(n/P,n%P)) ↑T:=by
    intro a ha b hb he
    have h1:=congrArg Prod.fst he
    have h2:=congrArg Prod.snd he
    change a/P=b/P at h1
    change a%P=b%P at h2
    calc
      a=a%P+P*(a/P):=(Nat.mod_add_div a P).symm
      _=b%P+P*(b/P):=by rw [h1,h2]
      _=b:=Nat.mod_add_div b P
  have hsub:F⊆(range (X/P+1))×ˢ R:=by
    intro z hz
    obtain ⟨n,hn,rfl⟩:=mem_image.mp hz
    have hh:=hT n hn
    have hcop:(P).Coprime (n%P):=by
      rw [Nat.coprime_comm]
      exact (ZMod.coprime_mod_iff_coprime n P).mpr hh.2.symm
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hh.1)),
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hP),hcop⟩⟩
  have h:=card_le_card hsub
  rw [show F.card=T.card from card_image_of_injOn hf,card_product,card_range,
    show R.card=P.totient from (Nat.totient_eq_card_coprime P).symm] at h
  exact h

theorem primorial_coprime_of_rough (K n:ℕ) (h:∀ p∈n.primeFactors,K<p) (hn:0<n) :
    (primorial K).Coprime n := by
  rw [primorial_eq_prod_primesLE]
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  have hpp:=Nat.prime_of_mem_primesLE hp
  apply hpp.coprime_iff_not_dvd.mpr
  intro hd
  exact (not_lt_of_ge (Nat.le_of_mem_primesLE hp)) (h p (hpp.mem_primeFactors hd hn.ne'))

theorem primorial_totient_ratio (K:ℕ) :
    ((primorial K).totient:ℝ)/(primorial K:ℝ)=(primeEulerProduct (K:ℝ))⁻¹ := by
  have hh:((primorial K).totient:ℝ)=(primorial K:ℝ)*
      ∏ p∈(primorial K).primeFactors,(1-(p:ℝ)⁻¹):=by
    have h:=congrArg (fun q:ℚ=>(q:ℝ)) (Nat.totient_eq_mul_prod_factors (primorial K))
    simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,Rat.cast_inv] using h
  rw [primeFactors_primorial] at hh
  rw [hh,primeEulerProduct,Nat.floor_natCast,Finset.prod_inv_distrib,inv_inv]
  simp only [one_div]
  field_simp [(show 0<(primorial K:ℝ) by exact_mod_cast primorial_pos K).ne']

theorem supply_rough_card_bound (X K:ℕ) (T:Finset ℕ)
    (hT:∀ n∈T,0<n∧n≤X∧∀ p∈n.primeFactors,K<p) :
    (T.card:ℝ)≤(X:ℝ)*(primeEulerProduct (K:ℝ))⁻¹+((primorial K).totient:ℝ) := by
  let P:=primorial K
  have hP:0<P:=primorial_pos K
  have hc:=coprime_roster_card X P hP T (fun n hn=>
    ⟨(hT n hn).2.1,primorial_coprime_of_rough K n (hT n hn).2.2 (hT n hn).1⟩)
  have hcR:(T.card:ℝ)≤(((X/P:ℕ):ℝ)+1)*(P.totient:ℝ):=by exact_mod_cast hc
  have hfloor:=Nat.floor_le (show 0≤(X:ℝ)/(P:ℝ) by positivity)
  rw [Nat.floor_div_natCast,Nat.floor_natCast] at hfloor
  have hRatio:((P.totient:ℝ)/(P:ℝ))=(primeEulerProduct (K:ℝ))⁻¹:=primorial_totient_ratio K
  calc
    _ ≤ (((X/P:ℕ):ℝ)+1)*(P.totient:ℝ):=hcR
    _ ≤ ((X:ℝ)/(P:ℝ)+1)*(P.totient:ℝ):=
      mul_le_mul_of_nonneg_right (add_le_add_left hfloor 1) (by positivity)
    _ = (X:ℝ)*((P.totient:ℝ)/(P:ℝ))+(P.totient:ℝ):=by ring
    _ = _ := by rw [hRatio]

/-- Uniform rough roster estimate as the prime cutoff grows. This proves
N0=o(x) for actual distinct tuple products, once they are embedded in
this literal integer roster. -/
theorem supply_rough_o_count (y:ℕ→ℝ) (hy:Tendsto y atTop atTop) :
    ∀ ε:ℝ,0<ε→∀ᶠ X:ℕ in atTop,∀ T:Finset ℕ,
      (∀ n∈T,0<n∧n≤X∧∀ p∈n.primeFactors,y X<(p:ℝ))→
      (T.card:ℝ)≤ε*(X:ℝ) := by
  intro ε hε
  have hEuler:=primeEulerProduct_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K,hK⟩:=(hEuler.eventually_ge_atTop (2/ε)).exists
  have hP:0<primeEulerProduct (K:ℝ):=primeEulerProduct_pos _
  have hInv:(primeEulerProduct (K:ℝ))⁻¹≤ε/2 := by
    rw [←one_div]
    apply (div_le_iff₀ hP).mpr
    have hh:2≤primeEulerProduct (K:ℝ)*ε:=(div_le_iff₀ hε).mp hK
    linarith
  let P:=((primorial K).totient:ℝ)
  filter_upwards [hy.eventually_ge_atTop (K:ℝ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*P/ε)] with X hY hX
  intro T hT
  have hcount:=supply_rough_card_bound X K T (fun n hn=>
    ⟨(hT n hn).1,(hT n hn).2.1,fun p hp=>by exact_mod_cast hY.trans_lt ((hT n hn).2.2 p hp)⟩)
  have hPsmall:P≤ε*(X:ℝ)/2:=by
    have hh:2*P≤(X:ℝ)*ε:=(div_le_iff₀ hε).mp hX
    linarith
  have hh:=mul_le_mul_of_nonneg_left hInv (show 0≤(X:ℝ) by positivity)
  change (T.card:ℝ)≤_+P at hcount
  linarith

end Erdos1189
