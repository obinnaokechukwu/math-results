module
public import Erdos1189.PowerPrimeChoices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators
open Filter

/-- Choice of the fixed exponents in the actual divisor supply proof. -/
theorem divisor_supply_parameters (δ:ℝ) (hδ:0<δ) (hδ':δ≤1/4) :
    ∃ j:ℕ, ∃ a b:ℝ, 0<j ∧ 0<a ∧ a<b ∧ b<δ/2 ∧
      1/2-δ/2<a*j ∧ b*j<1/2 := by
  obtain ⟨j,hj⟩:=exists_nat_gt (1/δ)
  have hj0:0<j:=by
    have h:0<(j:ℝ):=(by positivity : 0<1/δ).trans hj
    exact_mod_cast h
  have hj':0<(j:ℝ):=by positivity
  let a:ℝ:=(1/2-δ/4)/j
  let b:ℝ:=(1/2-δ/8)/j
  have ha:0<a:=div_pos (by linarith) hj'
  have hab:a<b:=div_lt_div_of_pos_right (by linarith) hj'
  have hja:a*j=1/2-δ/4:=by dsimp [a];field_simp
  have hjb:b*j=1/2-δ/8:=by dsimp [b];field_simp
  have hjδ:1<(j:ℝ)*δ:=(div_lt_iff₀ hδ).mp hj
  have hb:b<δ/2:=by
    dsimp [b]
    apply (div_lt_iff₀ hj').mpr
    nlinarith only [hjδ,hδ]
  exact ⟨j,a,b,hj0,ha,hab,hb,by linarith,by linarith⟩

private theorem floor_rpow_lower (x a:ℝ) (hx:0<x)
    (h:2≤x^(a/2)) : x^(a/2)≤(⌊x^a⌋₊:ℝ) := by
  have hh : x^a=(x^(a/2))^2 := by
    rw [←Real.rpow_mul_natCast hx.le]
    norm_num
  have hfloor:=Nat.lt_floor_add_one (x^a)
  rw [hh] at hfloor ⊢
  have hh' := mul_nonneg (sub_nonneg.mpr (by linarith : 1≤x^(a/2))) (sub_nonneg.mpr h)
  nlinarith only [hfloor,h,hh']

/-- Manuscript Lemma 8.1: a fixed positive proportion of sqrt(x)
actual integers through sqrt(x) divide lcm(1,..,floor(x^δ)). -/
theorem divisor_supply_eventually (δ:ℝ) (hδ:0<δ) (hδ':δ≤1/4) :
    ∃ c:ℝ,0<c ∧ ∀ᶠ x:ℝ in atTop,
      c*x^(1/2:ℝ) ≤ (boundedBaseDivisors ⌊x^δ⌋₊ ⌊x^(1/2:ℝ)⌋₊).card := by
  obtain ⟨j,a,b,hj,ha,hab,hbδ,haj,hbj⟩:=divisor_supply_parameters δ hδ hδ'
  obtain ⟨K,hK⟩:=exists_nat_gt (1/a)
  have hK':(1:ℝ)<(K:ℝ)*a:=(div_lt_iff₀ ha).mp hK
  have hE : (1/2:ℝ)<(a/2)*(K+1) := by nlinarith only [hK',ha]
  obtain ⟨m,hm,hmass⟩:=powerPrimeChoice_mass_eventually a b j ha hab hj
  have hb:0<b:=ha.trans hab
  refine ⟨m/(4*(2:ℝ)^K),by positivity,?_⟩
  have hAevent:∀ᶠ x:ℝ in atTop,2≤x^(a/2):=(tendsto_rpow_atTop (by positivity : 0<a/2)).eventually_ge_atTop _
  have hBevent:∀ᶠ x:ℝ in atTop,1≤x^b:=(tendsto_rpow_atTop hb).eventually_ge_atTop _
  have hXevent:∀ᶠ x:ℝ in atTop,2≤x^(1/2:ℝ):=(tendsto_rpow_atTop (by norm_num : 0<(1/2:ℝ))).eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop (1:ℝ),hAevent,hBevent,hXevent,hmass] with x hx hA2 hB1 hX2 hmassx
  have hx0:0<x:=by linarith
  let A:=⌊x^a⌋₊
  let B:=⌊x^b⌋₊
  let V:=⌊x^(δ/2)⌋₊
  let X:=⌊x^(1/2:ℝ)⌋₊
  let Y:=⌊x^δ⌋₊
  let F:=primeChoiceSets (powerPrimeWindows a b x j)
  have hAlow:x^(a/2)≤(A:ℝ):=floor_rpow_lower x a hx0 hA2
  have hA:2≤A:=by exact_mod_cast hA2.trans hAlow
  have hB:1≤B:=Nat.le_floor (by simpa only [Nat.cast_one] using hB1)
  have hKbound:X<A^(K+1):=by
    have hpow : (x^(a/2))^(K+1)≤(A:ℝ)^(K+1):=
      pow_le_pow_left₀ (Real.rpow_nonneg hx0.le _) hAlow _
    have hxp : x^(1/2:ℝ)<(x^(a/2))^(K+1):=by
      rw [←Real.rpow_mul_natCast hx0.le]
      apply Real.rpow_lt_rpow_of_exponent_lt hx
      push_cast
      exact hE
    have hX' : (X:ℝ)≤x^(1/2:ℝ):=Nat.floor_le (Real.rpow_nonneg hx0.le _)
    exact_mod_cast hX'.trans_lt (hxp.trans_le hpow)
  have hY:B*V≤Y:=by
    apply Nat.le_floor
    rw [Nat.cast_mul]
    have hu:(B:ℝ)≤x^b:=Nat.floor_le (Real.rpow_nonneg hx0.le _)
    have hv:(V:ℝ)≤x^(δ/2):=Nat.floor_le (Real.rpow_nonneg hx0.le _)
    calc
      _ ≤ x^b*x^(δ/2):=mul_le_mul hu hv (Nat.cast_nonneg _) (Real.rpow_nonneg hx0.le _)
      _ = x^(b+δ/2):=(Real.rpow_add hx0 _ _).symm
      _ ≤ x^δ:=Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
  have hbounds (P:Finset ℕ) (hP:P∈F) (p:ℕ) (hp:p∈P) :
      p.Prime ∧ x^a<(p:ℝ) ∧ (p:ℝ)≤x^b :=
    powerPrimeChoice_bounds hj ha hab.le hx hP hp
  have hcard (P:Finset ℕ) (hP:P∈F) : P.card=j:=by
    have h:=primeChoiceSets_card_each _ (powerPrimeWindows_disjoint ha hab.le hx) hP
    simpa [powerPrimeWindows] using h
  have hProdLow (P:Finset ℕ) (hP:P∈F) :
      x^(a*j)≤((∏ p∈P,p:ℕ):ℝ) := by
    rw [Real.rpow_mul_natCast hx0.le,←hcard P hP,←Finset.prod_const,Nat.cast_prod]
    exact Finset.prod_le_prod₀ (fun _ _=>Real.rpow_nonneg hx0.le _) (fun p hp=>(hbounds P hP p hp).2.1.le)
  have hProdHigh (P:Finset ℕ) (hP:P∈F) :
      ((∏ p∈P,p:ℕ):ℝ)≤x^(b*j) := by
    rw [Real.rpow_mul_natCast hx0.le,←hcard P hP,←Finset.prod_const,Nat.cast_prod]
    exact Finset.prod_le_prod₀ (fun _ _=>Nat.cast_nonneg _) (fun p hp=>(hbounds P hP p hp).2.2)
  have hF : ∀ P∈F,∀ p∈P,p.Prime ∧ A≤p ∧ p≤B:=by
    intro P hP p hp
    have h:=hbounds P hP p hp
    refine ⟨h.1,?_,Nat.le_floor h.2.2⟩
    have hA':(A:ℝ)≤x^a:=Nat.floor_le (Real.rpow_nonneg hx0.le _)
    exact_mod_cast hA'.trans h.2.1.le
  have hV:∀ P∈F,X/(∏ p∈P,p)≤V:=by
    intro P hP
    apply Nat.le_floor
    have hX':(X:ℝ)≤x^(1/2:ℝ):=Nat.floor_le (Real.rpow_nonneg hx0.le _)
    have hPr:=hProdLow P hP
    have hpos:0<x^(a*j):=Real.rpow_pos_of_pos hx0 _
    calc
      _ ≤ (X:ℝ)/((∏ p∈P,p:ℕ):ℝ):=Nat.cast_div_le
      _ ≤ x^(1/2:ℝ)/x^(a*j):=div_le_div₀ (Real.rpow_nonneg hx0.le _) hX' hpos hPr
      _ = x^(1/2-a*j):=(Real.rpow_sub hx0 _ _).symm
      _ ≤ x^(δ/2):=Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
  have hX:∀ P∈F,(∏ p∈P,p)≤X:=fun P hP=>Nat.le_floor
    ((hProdHigh P hP).trans (Real.rpow_le_rpow_of_exponent_le hx.le hbj.le))
  have hfinite:=divisor_supply_finite F A B V X Y K hA hB hKbound hY hF hV hX
  have hmass' : m≤∑ P∈F,((∏ p∈P,p:ℕ):ℝ)⁻¹:=by
    refine hmassx.trans_eq ?_
    change (∑ P∈F,∏ p∈P,(p:ℝ)⁻¹) = _
    apply Finset.sum_congr rfl
    intro P _
    rw [Finset.prod_inv_distrib,Nat.cast_prod]
  have hh : (X:ℝ)/2*m≤(2:ℝ)^K*(boundedBaseDivisors Y X).card:=
    (mul_le_mul_of_nonneg_left hmass' (by positivity)).trans hfinite
  have hXlow:x^(1/2:ℝ)/2≤(X:ℝ):=by
    have h:=Nat.lt_floor_add_one (x^(1/2:ℝ))
    dsimp [X]
    linarith
  change m/(4*(2:ℝ)^K)*x^(1/2:ℝ)≤(boundedBaseDivisors Y X).card
  have hp:0<(2:ℝ)^K:=by positivity
  have hlow := mul_le_mul_of_nonneg_right hXlow hm.le
  have hfinal : m*x^(1/2:ℝ) ≤ (boundedBaseDivisors Y X).card*(4*(2:ℝ)^K) := by
    nlinarith only [hh,hlow]
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity)).mpr hfinal

end Erdos1189
