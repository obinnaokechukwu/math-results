module
public import Erdos1189.DisjointPrimeChoices
public import Erdos1189.PrimeInterval
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators
open Filter

noncomputable def splitExponent (a b:ℝ) (j i:ℕ) : ℝ :=
  a+(i:ℝ)*((b-a)/j)

noncomputable def powerPrimeWindows (a b x:ℝ) (j:ℕ) : List (Finset ℕ) :=
  (List.range j).map (fun i=>primeListInterval
    (x^splitExponent a b j i) (x^splitExponent a b j (i+1)))

theorem splitExponent_mono {a b:ℝ} {j:ℕ} (hab:a≤b) :
    Monotone (splitExponent a b j) := by
  intro i k hik
  unfold splitExponent
  exact add_le_add (le_refl a) (mul_le_mul_of_nonneg_right
    (show (i:ℝ) ≤ (k:ℝ) by exact_mod_cast hik) (div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg j)))

theorem splitExponent_end (a b:ℝ) {j:ℕ} (hj:0<j) :
    splitExponent a b j j=b := by
  unfold splitExponent
  have hj':(j:ℝ)≠0:=by positivity
  field_simp
  ring

theorem powerPrimeWindows_disjoint {a b x:ℝ} {j:ℕ}
    (_ha:0<a) (hab:a≤b) (hx:1<x) :
    (powerPrimeWindows a b x j).Pairwise Disjoint := by
  unfold powerPrimeWindows
  apply List.pairwise_map.mpr
  apply List.pairwise_lt_range.imp
  intro i k hik
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have hi0:0≤x^splitExponent a b j i:=Real.rpow_nonneg (by linarith) _
  have hk0:0≤x^splitExponent a b j k:=Real.rpow_nonneg (by linarith) _
  have hi1: x^splitExponent a b j i≤x^splitExponent a b j (i+1):=
    Real.rpow_le_rpow_of_exponent_le hx.le (splitExponent_mono hab (by omega))
  have hk1: x^splitExponent a b j k≤x^splitExponent a b j (k+1):=
    Real.rpow_le_rpow_of_exponent_le hx.le (splitExponent_mono hab (by omega))
  have hbetween: x^splitExponent a b j (i+1)≤x^splitExponent a b j k:=
    Real.rpow_le_rpow_of_exponent_le hx.le (splitExponent_mono hab (by omega))
  have hp' := (primeListInterval_mem hi0 (hi0.trans hi1)).mp hp
  have hq' := (primeListInterval_mem hk0 (hk0.trans hk1)).mp hq
  exact (not_lt_of_ge (hp'.2.2.trans hbetween)) hq'.2.1

theorem powerPrimeChoice_bounds {a b x:ℝ} {j:ℕ}
    (hj:0<j) (_ha:0<a) (hab:a≤b) (hx:1<x)
    {P:Finset ℕ} (hP:P∈primeChoiceSets (powerPrimeWindows a b x j))
    {p:ℕ} (hp:p∈P) :
    p.Prime ∧ x^a<(p:ℝ) ∧ (p:ℝ)≤x^b := by
  obtain ⟨U,hU,hpU⟩:=primeChoiceSets_origin _ hP hp
  obtain ⟨i,hi,he⟩:=List.mem_map.mp hU
  have hi':i<j:=List.mem_range.mp hi
  rw [←he] at hpU
  have ha_i:a≤splitExponent a b j i:=by
    unfold splitExponent
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)))
  have hb_i:splitExponent a b j (i+1)≤b:=by
    exact (splitExponent_mono (j:=j) hab (show i+1≤j by omega)).trans_eq (splitExponent_end a b hj)
  have hlo:0≤x^splitExponent a b j i:=Real.rpow_nonneg (by linarith) _
  have hhi:0≤x^splitExponent a b j (i+1):=Real.rpow_nonneg (by linarith) _
  have hp' := (primeListInterval_mem hlo hhi).mp hpU
  exact ⟨hp'.1,(Real.rpow_le_rpow_of_exponent_le hx.le ha_i).trans_lt hp'.2.1,
    hp'.2.2.trans (Real.rpow_le_rpow_of_exponent_le hx.le hb_i)⟩

private theorem list_prod_lower (w:Finset ℕ→ℝ) (L:List (Finset ℕ)) (c:ℝ)
    (hc:0≤c) (h:∀ U∈L,c≤w U) : c^L.length≤(L.map w).prod := by
  induction L with
  | nil => simp
  | cons U V ih =>
    have hu:=h U (by simp)
    have hv:=ih (fun W hW=>h W (by simp [hW]))
    simp only [List.length_cons,List.map_cons,List.prod_cons,pow_succ']
    exact mul_le_mul hu hv (pow_nonneg hc _) (hc.trans hu)

/-- Fixed-width power windows, split into j disjoint subwindows, have
positive reciprocal product mass uniformly for all sufficiently large x. -/
theorem powerPrimeChoice_mass_eventually (a b:ℝ) (j:ℕ)
    (ha:0<a) (hab:a<b) (hj:0<j) :
    ∃ c:ℝ,0<c ∧ ∀ᶠ x:ℝ in atTop,
      c ≤ ∑ P∈primeChoiceSets (powerPrimeWindows a b x j),
        ∏ p∈P,(p:ℝ)⁻¹ := by
  obtain ⟨C,hC,herr⟩:=primePowerInterval_reciprocal_error
  let s:ℝ:=(b-a)/j
  have hs:0<s:=by dsimp [s];positivity
  let d:ℝ:=Real.log (1+s/b)
  have hb:0<b:=ha.trans hab
  have hd:0<d:=Real.log_pos (by have hh:0<s/b:=div_pos hs hb; linarith)
  let c:=d/2
  have hc:0<c:=by dsimp [c];positivity
  refine ⟨c^j,pow_pos hc _,?_⟩
  have hLog:∀ᶠ x:ℝ in atTop, max 1 (4*C/(a*d))≤Real.log x:=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have hPow:∀ᶠ x:ℝ in atTop, 2≤x^a:=(tendsto_rpow_atTop ha).eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop (1:ℝ),hLog,hPow] with x hx hl hxa
  have hl0:0<Real.log x:=Real.log_pos hx
  have hdisj:=powerPrimeWindows_disjoint (j:=j) ha hab.le hx
  rw [primeChoiceSets_mass _ hdisj]
  have hL:=list_prod_lower (fun U=>∑ p∈U,(p:ℝ)⁻¹) (powerPrimeWindows a b x j) c hc.le
  have hlen:(powerPrimeWindows a b x j).length=j:=by simp [powerPrimeWindows]
  rw [hlen] at hL
  apply hL
  intro U hU
  obtain ⟨i,hi,he⟩:=List.mem_map.mp hU
  rw [←he]
  let l:=splitExponent a b j i
  let r:=splitExponent a b j (i+1)
  have hli:a≤l:=by
    dsimp [l,splitExponent]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sub_nonneg.mpr hab.le) (Nat.cast_nonneg _)))
  have hlp:0<l:=ha.trans_le hli
  have hri:l≤r:=splitExponent_mono (j:=j) hab.le (show i ≤ i+1 by omega)
  have hri':r≤b:=by
    exact (splitExponent_mono (j:=j) hab.le (show i+1≤j by have:=List.mem_range.mp hi;omega)).trans_eq (splitExponent_end a b hj)
  have hstep:r=l+s:=by dsimp [l,r,splitExponent,s];rw [Nat.cast_add,Nat.cast_one];ring
  have hratio:1+s/b≤r/l:=by
    rw [hstep,add_div,div_self hlp.ne']
    have h:=div_le_div_of_nonneg_left hs.le hlp (hri.trans hri')
    linarith
  have hdle:d≤Real.log (r/l):=Real.log_le_log (by positivity) hratio
  have hmass:=herr l r x hlp hri hx
    (hxa.trans (Real.rpow_le_rpow_of_exponent_le hx.le hli))
  have haux : C/(a*Real.log x)≤d/4:=by
    apply (div_le_iff₀ (mul_pos ha hl0)).mpr
    have hh:4*C/(a*d)≤Real.log x:=(le_max_right _ _).trans hl
    have hh':4*C≤Real.log x*(a*d):=(div_le_iff₀ (mul_pos ha hd)).mp hh
    nlinarith
  have he1:C/(l*Real.log x)≤C/(a*Real.log x):=
    div_le_div_of_nonneg_left hC (mul_pos ha hl0) (mul_le_mul_of_nonneg_right hli hl0.le)
  have he2:C/(r*Real.log x)≤C/(a*Real.log x):=
    div_le_div_of_nonneg_left hC (mul_pos ha hl0) (mul_le_mul_of_nonneg_right (hli.trans hri) hl0.le)
  change c≤∑ p∈primeListInterval (x^l) (x^r),(p:ℝ)⁻¹
  dsimp [c]
  linarith [(abs_le.mp hmass).1]

end Erdos1189
