module
public import Erdos1189.OptionalBandCost
public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators
open Filter

def oddPrimeExtras (Y:ℕ) : Finset ℕ := (Nat.primesLE Y).erase 2

def oddExtraCost (Y:ℕ) : ℕ:=∑ p∈oddPrimeExtras Y,(p-1)

theorem oddExtraCost_sorted (Y:ℕ) :
    (((oddPrimeExtras Y).sort).map (fun p=>p-1)).sum=oddExtraCost Y := by
  classical
  unfold oddExtraCost
  rw [←List.sum_toFinset _ ((oddPrimeExtras Y).sort_nodup _)]
  congr
  ext p
  simp

/-- Sorted actual labels with every cost fitting the earlier costs
form a gap-free sequence. -/
theorem gapFree_sorted_before (L:List ℕ) (w:ℕ→ℕ) (U:ℕ)
    (hL:L.Pairwise (·<·))
    (h:∀ p∈L,w p≤U+((L.filter (fun q=>q<p)).map w).sum+1) :
    gapFreeFrom w U L := by
  induction L generalizing U with
  | nil=>trivial
  | cons r L ih=>
    obtain ⟨hr,hL'⟩:=List.pairwise_cons.mp hL
    have hnil:(L.filter (fun q=>q<r))=[]:=List.filter_eq_nil_iff.mpr
      (fun q hq=>by simp [not_lt_of_ge (hr q hq).le])
    have hr' : w r≤U+1:=by
      have hh:=h r (by simp)
      simpa [hnil] using hh
    refine ⟨hr',ih (U+w r) hL' ?_⟩
    intro p hp
    have hh:=h p (List.mem_cons_of_mem _ hp)
    simpa [hr p hp,Nat.add_assoc] using hh

/-- A sufficiently large prime q is paid for by the actual preceding
odd primes in the band (q/4,q/2]. -/
theorem prior_odd_cost_eventually :
    ∀ᶠ q:ℝ in atTop, q≤(optionalBandCost (q/2):ℝ) := by
  have ht:Tendsto (fun q:ℝ=>q/2) atTop atTop:=tendsto_id.atTop_div_const (by norm_num)
  have hBand:=ht.eventually optionalBandCost_eventually
  filter_upwards [eventually_ge_atTop (2048:ℝ),hBand] with q hq hcost
  let u:=q/2
  have hu:1024≤u:=by dsimp [u];linarith
  have hu0:0<u:=by linarith
  have hl:0<Real.log u:=Real.log_pos (by linarith)
  have hs:32≤Real.sqrt u:=by
    have he: Real.sqrt 1024=32:=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [←he]
    exact Real.sqrt_le_sqrt hu
  have hs2:=Real.sq_sqrt hu0.le
  have hlog:=Real.log_le_rpow_div hu0.le (by norm_num : 0<(1/2:ℝ))
  rw [←Real.sqrt_eq_rpow] at hlog
  have hbound:16*Real.log u≤u:=by
    have hh:=mul_nonneg (Real.sqrt_nonneg u) (sub_nonneg.mpr hs)
    nlinarith only [hh,hs2,hlog]
  have hpay:2*u≤u^2/(8*Real.log u):=by
    apply (le_div_iff₀ (mul_pos (by norm_num) hl)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hbound hu0.le]
  have hpay':q≤u^2/(8*Real.log u):=by dsimp [u] at hpay ⊢;linarith
  exact hpay'.trans hcost

/-- A fixed binary prefix pays all finitely many exceptions. Every
odd prime after that is paid by *actual* smaller odd prime extras. -/
theorem odd_prime_prior_budget :
    ∃ J:ℕ,∀ Y p:ℕ,p∈oddPrimeExtras Y →
      p-1≤J+(∑ q∈(oddPrimeExtras Y).filter (fun q=>q<p),(q-1))+1 := by
  obtain ⟨R,hR⟩:=eventually_atTop.mp prior_odd_cost_eventually
  obtain ⟨J,hJ⟩:=exists_nat_gt (max R 8)
  refine ⟨J,?_⟩
  intro Y p hp
  by_cases hpJ:p≤J
  · omega
  have hpR:R≤(p:ℝ):=by
    have h1: (J:ℝ)<(p:ℝ):=by exact_mod_cast Nat.lt_of_not_ge hpJ
    exact (le_max_left _ _).trans (hJ.le.trans h1.le)
  have hp8:8<(p:ℝ):=by
    have h1: (J:ℝ)<(p:ℝ):=by exact_mod_cast Nat.lt_of_not_ge hpJ
    exact ((le_max_right _ _).trans_lt hJ).trans h1
  have hpay:(p:ℝ)≤(optionalBandCost ((p:ℝ)/2):ℝ):=hR _ hpR
  have hsub:optionalBand ((p:ℝ)/2)⊆(oddPrimeExtras Y).filter (fun q=>q<p):=by
    intro q hq
    have hq':= (primeListInterval_mem
      (by positivity : 0≤(p:ℝ)/2/2) (by positivity : 0≤(p:ℝ)/2)).mp hq
    have hqp:q<p:=by
      have hh:(q:ℝ)<(p:ℝ):=by linarith [hq'.2.2]
      exact_mod_cast hh
    have hq2:q≠2:=by
      have hh:2<(q:ℝ):=by linarith [hq'.2.1]
      exact fun he=>by subst q;norm_num at hh
    have hpY: p≤Y:=(Nat.mem_primesLE.mp (Finset.mem_erase.mp hp).2).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq2,Nat.mem_primesLE.mpr ⟨hqp.le.trans hpY,hq'.1⟩⟩,hqp⟩
  have hle:optionalBandCost ((p:ℝ)/2)≤∑ q∈(oddPrimeExtras Y).filter (fun q=>q<p),(q-1):=
    Finset.sum_le_sum_of_subset hsub
  have hpayN:p≤optionalBandCost ((p:ℝ)/2):=by exact_mod_cast hpay
  omega

theorem odd_extras_gapFree :
    ∃ J:ℕ,∀ Y:ℕ,gapFreeFrom (fun p:ℕ=>p-1) J (oddPrimeExtras Y).sort := by
  obtain ⟨J,hJ⟩:=odd_prime_prior_budget
  refine ⟨J,fun Y=>?_⟩
  apply gapFree_sorted_before _ _ _ (Finset.sortedLT_sort _).pairwise
  intro p hp
  let L:=(oddPrimeExtras Y).sort.filter (fun q=>q<p)
  have he : L.toFinset=(oddPrimeExtras Y).filter (fun q=>q<p):=by
    ext q
    simp [L]
  have hs : (L.map (fun q=>q-1)).sum=
      ∑ q∈(oddPrimeExtras Y).filter (fun q=>q<p),(q-1):=by
    rw [←List.sum_toFinset _ ((Finset.sort_nodup _ _).filter _),he]
  exact hs.symm ▸ hJ Y p ((Finset.mem_sort _).mp hp)

/-- Binary extras are optional at consecutive additional binary
levels, each having cost one. They realize all integers through J. -/
theorem binary_extras_select (J k:ℕ) (hk:k≤J) :
    ∃ M:List ℕ,M.Sublist (List.range J) ∧ (M.map (fun _ => (1:ℕ))).sum=k := by
  have h : gapFreeFrom (fun _:ℕ=>1) 0 (List.range J):=
    gapFreeFrom_of_bounded _ _ _ (by simp)
  apply gapFree_select_zero _ _ h k
  simpa using hk

end Erdos1189
