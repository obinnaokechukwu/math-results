module
public import Erdos1189.MainConstructionModel
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter Finset
open scoped Topology

noncomputable def cutoffFamilyWeight (F:Finset (Finset ℕ)) (z:ℝ) : ℝ := ∑ S∈F,z^S.card

def CutoffDensityProfile (F:ℕ→Finset (Finset ℕ)) : Prop :=
  ∀ (k:ℕ→ℕ) (t:ℝ),0<t→t<1-Real.log 2→
    Tendsto (fun x:ℕ=>(k x:ℝ)/(x:ℝ)) atTop (𝓝 t)→
    Tendsto (fun x:ℕ=>Real.log (((F x).filter (fun S=>S.card=k x)).card:ℝ)/(x:ℝ))
      atTop (𝓝 ((1-Real.log 2)*binaryEntropy (t/(1-Real.log 2))))

theorem cutoffFamilyWeight_nonneg (F:Finset (Finset ℕ)) {z:ℝ} (hz:0≤z) : 0≤cutoffFamilyWeight F z:=by
  unfold cutoffFamilyWeight
  positivity

theorem cutoffFamilyWeight_pos {F:Finset (Finset ℕ)} (hn:F.Nonempty) {z:ℝ} (hz:0<z) : 0<cutoffFamilyWeight F z:=by
  obtain ⟨S,hS⟩:=hn
  unfold cutoffFamilyWeight
  exact (pow_pos hz S.card).trans_le (single_le_sum (fun _ _=>pow_nonneg hz.le _) hS)

theorem cutoffFamilyWeight_upper (F:Finset (Finset ℕ)) (U:Finset ℕ)
    (hF:∀ S∈F,S⊆U) {z:ℝ} (hz:0<z) : cutoffFamilyWeight F z≤(1+z)^U.card := by
  classical
  have hSub:F⊆U.powerset:=fun S hS=>mem_powerset.mpr (hF S hS)
  unfold cutoffFamilyWeight
  refine (sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _=>pow_nonneg hz.le _)).trans_eq ?_
  rw [sum_powerset_apply_card]
  simpa only [one_pow,mul_one,nsmul_eq_mul,mul_comm,add_comm] using (add_pow z 1 U.card).symm

theorem cutoffFamilyWeight_lower (F:Finset (Finset ℕ)) (k:ℕ) {z:ℝ} (hz:0<z) :
    ((F.filter (fun S=>S.card=k)).card:ℝ)*z^k≤cutoffFamilyWeight F z := by
  classical
  unfold cutoffFamilyWeight
  have hSum : (∑ S∈F.filter (fun S=>S.card=k),z^S.card)=((F.filter (fun S=>S.card=k)).card:ℝ)*z^k := by
    calc
      _=∑ _S∈F.filter (fun S=>S.card=k),z^k:=sum_congr rfl (fun S hS=>by rw [(mem_filter.mp hS).2])
      _=_:=by simp [nsmul_eq_mul]
  rw [←hSum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>pow_nonneg hz.le _)

theorem binaryEntropy_pos {u:ℝ} (hu:0<u) (hu1:u<1) : 0<binaryEntropy u := by
  have h1:=Real.log_neg hu hu1
  have h2:=Real.log_neg (by linarith : 0<1-u) (by linarith : 1-u<1)
  unfold binaryEntropy
  nlinarith [mul_neg_of_pos_of_neg hu h1,mul_neg_of_pos_of_neg (show 0<1-u by linarith) h2]

theorem binaryEntropy_tilt (z:ℝ) (hz:0<z) :
    binaryEntropy (z/(1+z))+(z/(1+z))*Real.log z=Real.log (1+z) := by
  have h1:0<1+z:=by linarith
  have he:1-z/(1+z)=1/(1+z):=by field_simp;ring
  unfold binaryEntropy
  rw [he,Real.log_div hz.ne' h1.ne',Real.log_div one_ne_zero h1.ne',Real.log_one]
  field_simp
  ring

theorem density_optimal_index_ratio (t:ℝ) (ht:0<t) :
    Tendsto (fun x:ℕ=>(⌊t*(x:ℝ)⌋₊:ℝ)/(x:ℝ)) atTop (𝓝 t) := by
  have hNat:Tendsto (fun x:ℕ=>(x:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun x:ℕ=>t*(x:ℝ)) atTop atTop:=hNat.const_mul_atTop ht
  have hFloor := (tendsto_nat_floor_div_atTop (R:=ℝ)).comp ht'
  have h := hFloor.const_mul t
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with x hx
  have hx0:0<(x:ℝ):=by exact_mod_cast hx
  change t*((⌊t*(x:ℝ)⌋₊:ℝ)/(t*(x:ℝ)))=(⌊t*(x:ℝ)⌋₊:ℝ)/(x:ℝ)
  field_simp [ht.ne',hx0.ne']

/-- Every actual density-profile family, with the actual available cutoff
universe as an upper roster, has the stated partition-function asymptotic. -/
theorem cutoff_partition_limit (F:ℕ→Finset (Finset ℕ)) (hF:∀ x S,S∈F x→S⊆availableModuli x)
    (hD:CutoffDensityProfile F) (z:ℝ) (hz:0<z) :
    Tendsto (fun x:ℕ=>Real.log (cutoffFamilyWeight (F x) z)/(x:ℝ)) atTop
      (𝓝 ((1-Real.log 2)*Real.log (1+z))) := by
  let c:=1-Real.log 2
  let u:=z/(1+z)
  let t:=c*u
  have hc:0<c:=density_constant_bounds.1
  have hu:0<u:=div_pos hz (by linarith)
  have hu1:u<1:=(div_lt_iff₀ (by linarith)).mpr (by linarith)
  have ht:0<t:=mul_pos hc hu
  have htc:t<c:=by dsimp [t];nlinarith
  let k:ℕ→ℕ:=fun x=>⌊t*(x:ℝ)⌋₊
  have hk:Tendsto (fun x:ℕ=>(k x:ℝ)/(x:ℝ)) atTop (𝓝 t):=density_optimal_index_ratio t ht
  have hDensity:=hD k t ht htc hk
  have htu:t/c=u:=by unfold t;field_simp
  rw [htu] at hDensity
  have hEntropy:0<c*binaryEntropy u:=mul_pos hc (binaryEntropy_pos hu hu1)
  have hNon:=hDensity.eventually (lt_mem_nhds hEntropy)
  have hLower:=hDensity.add (hk.mul_const (Real.log z))
  have hLimit:c*binaryEntropy u+t*Real.log z=c*Real.log (1+z):=by
    unfold t
    nlinarith [congrArg (fun s:ℝ=>c*s) (binaryEntropy_tilt z hz)]
  rw [hLimit] at hLower
  have hUpper:=available_card_ratio.mul_const (Real.log (1+z))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hEv:=hLower.eventually (lt_mem_nhds ha)
    filter_upwards [hEv,hNon,eventually_ge_atTop (1:ℕ)] with x hEv hn hx
    let N:=((F x).filter (fun S=>S.card=k x)).card
    have hx0:0<(x:ℝ):=by exact_mod_cast hx
    have hN:0<N:=by
      by_contra! hzero
      have he:N=0:=Nat.eq_zero_of_le_zero hzero
      change 0<Real.log (N:ℝ)/(x:ℝ) at hn
      simp [he] at hn
    have hN0:0<(N:ℝ):=by exact_mod_cast hN
    have hZ:=cutoffFamilyWeight_lower (F x) (k x) hz
    have hlog:=Real.log_le_log (mul_pos hN0 (pow_pos hz _)) hZ
    rw [Real.log_mul hN0.ne' (pow_ne_zero _ hz.ne'),Real.log_pow] at hlog
    have hM:=div_le_div_of_nonneg_right hlog hx0.le
    change a<Real.log (N:ℝ)/(x:ℝ)+(k x:ℝ)/(x:ℝ)*Real.log z at hEv
    have hEq:Real.log (N:ℝ)/(x:ℝ)+(k x:ℝ)/(x:ℝ)*Real.log z=
        (Real.log (N:ℝ)+(k x:ℝ)*Real.log z)/(x:ℝ):=by ring
    rw [hEq] at hEv
    exact hEv.trans_le hM
  · intro b hb
    have hEv:=hUpper.eventually (gt_mem_nhds hb)
    filter_upwards [hEv,hNon,eventually_ge_atTop (1:ℕ)] with x hEv hn hx
    let N:=((F x).filter (fun S=>S.card=k x)).card
    have hx0:0<(x:ℝ):=by exact_mod_cast hx
    have hN:0<N:=by
      by_contra! hzero
      have he:N=0:=Nat.eq_zero_of_le_zero hzero
      change 0<Real.log (N:ℝ)/(x:ℝ) at hn
      simp [he] at hn
    have hPos:0<cutoffFamilyWeight (F x) z:=
      (mul_pos (by exact_mod_cast hN : 0<(N:ℝ)) (pow_pos hz _)).trans_le (cutoffFamilyWeight_lower (F x) (k x) hz)
    have hlog:=Real.log_le_log hPos (cutoffFamilyWeight_upper (F x) (availableModuli x) (hF x) hz)
    rw [Real.log_pow] at hlog
    have hM:=div_le_div_of_nonneg_right hlog hx0.le
    have hEq:(((availableModuli x).card:ℝ)*Real.log (1+z))/(x:ℝ)=
        ((availableModuli x).card:ℝ)/(x:ℝ)*Real.log (1+z):=by ring
    rw [hEq] at hM
    exact hM.trans_lt hEv

theorem cutoffPolynomial_eval (x:ℕ) (z:ℝ) :
    cutoffFamilyWeight (cutoffRoster x) z=(cutoffPolynomial x).sum (fun k a=>(a:ℝ)*z^k) := by
  classical
  unfold cutoffFamilyWeight cutoffPolynomial
  induction (cutoffRoster x) using Finset.induction_on with
  | empty => simp
  | @insert S F hS ih =>
    rw [Finset.sum_insert hS,Finset.sum_insert hS,Finsupp.sum_add_index (by simp) (fun _ a b=>by simp [Nat.cast_add,add_mul]),Finsupp.sum_single_index (by simp),←ih]
    simp

end Erdos1189
