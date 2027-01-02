module
public import Erdos1189.MainConstructionModel
public import Erdos1189.CommonLogLimits
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter
open scoped Topology Asymptotics

theorem main_reciprocal_ratio (h:DenseConstruction) :
    Tendsto (fun k:ℕ=>(enumeratedR k:ℝ)/Real.log (k:ℝ)) atTop (𝓝 (3/2-Real.log 2)) := by
  let c:=1-Real.log 2
  let r:=3/2-Real.log 2
  have hc:0<c:=density_constant_bounds.1
  have hc1:c<1:=density_constant_bounds.2
  have hr:r=c+1/2:=by dsimp [c,r];ring
  obtain ⟨C,hC,hUpper⟩:=enumeratedR_upper
  have hLog:Tendsto (fun k:ℕ=>Real.log (k:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hErr:Tendsto (fun k:ℕ=>C*(1/Real.log (k:ℝ)+Real.log (Real.log (k:ℝ))/Real.log (k:ℝ))) atTop (𝓝 0):=by
    have hOne:Tendsto (fun k:ℕ=>1/Real.log (k:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop hLog
    simpa only [add_zero,mul_zero] using (hOne.add loglog_div_log_tendsto).const_mul C
  apply tendsto_order.mpr
  constructor
  · intro b hb
    change b<r at hb
    let ε:=min (c/8) ((r-b)/2)
    have he:0<ε:=lt_min (by linarith) (by linarith)
    have hec:ε<c/4:=(min_le_left _ _).trans_lt (by linarith)
    have hEb:ε≤(r-b)/2:=min_le_right _ _
    filter_upwards [dense_construction_inverse h ε he hec,eventually_ge_atTop (2:ℕ)] with k hk hk2
    let a:=c-2*ε
    let x:=⌈(k:ℝ)/a⌉₊
    obtain ⟨S,hI,hCard,hMax,hW⟩:=hk
    have ha:0<a:=by unfold a;linarith
    have hax:a<1:=by unfold a;linarith
    have hkR:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
    have hx:(k:ℝ)≤(x:ℝ):=by
      have h:=Nat.le_ceil ((k:ℝ)/a)
      have h' : (k:ℝ)≤(k:ℝ)/a:=(le_div_iff₀ ha).mpr (by nlinarith)
      exact h'.trans h
    have hWmax:(reciprocalWeight S:ℝ)≤(enumeratedR k:ℝ):=by
      exact_mod_cast le_maxOrZero ((irreducibleRoster k).image reciprocalWeight) (reciprocalWeight S)
        (Finset.mem_image.mpr ⟨S,(irreducibleRoster_spec k S).mpr ⟨hI,hCard⟩,rfl⟩)
    have hLogk:0<Real.log (k:ℝ):=Real.log_pos (by exact_mod_cast (show 1<k by omega))
    have hLogx:=Real.log_le_log hkR hx
    have hNon:0≤r-ε:=by linarith
    change (r-ε)*Real.log (x:ℝ)≤(reciprocalWeight S:ℝ) at hW
    have hLower := (mul_le_mul_of_nonneg_left hLogx hNon).trans (hW.trans hWmax)
    apply (lt_div_iff₀ hLogk).mpr
    exact (mul_lt_mul_of_pos_right (show b<r-ε by linarith) hLogk).trans_le hLower
  · intro b hb
    have hSmall:=hErr.eventually (gt_mem_nhds (show 0<b-r by linarith))
    filter_upwards [hSmall,hLog.eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4:ℕ)] with k he hl hk
    have hU:=hUpper k hk hl
    have hL:0<Real.log (k:ℝ):=by linarith
    apply (div_lt_iff₀ hL).mpr
    have hErrmul : C*(1+Real.log (Real.log (k:ℝ)))<(b-r)*Real.log (k:ℝ):=by
      have hh: C*(1/Real.log (k:ℝ)+Real.log (Real.log (k:ℝ))/Real.log (k:ℝ))=
          C*(1+Real.log (Real.log (k:ℝ)))/Real.log (k:ℝ):=by ring
      rw [hh] at he
      exact (div_lt_iff₀ hL).mp he
    change (enumeratedR k:ℝ)≤r*Real.log (k:ℝ)+C*(1+Real.log (Real.log (k:ℝ))) at hU
    linarith

theorem main_minimum_ratio (h:DenseConstruction) :
    Tendsto (fun k:ℕ=>(enumeratedm k:ℝ)/(k:ℝ)) atTop (𝓝 (1/(1-Real.log 2))) := by
  let c:=1-Real.log 2
  have hc:0<c:=density_constant_bounds.1
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases ha0:0≤a
    · let b:ℝ:=c+(1-a*c)/(2*(a+1))
      have hGap:0<1-a*c:=by
        have hh:=(lt_div_iff₀ hc).mp ha
        linarith
      have hb:c<b:=by unfold b;exact lt_add_of_pos_right _ (div_pos hGap (by linarith))
      have hb0:0<b:=hc.trans hb
      have hab:a*b<1:=by
        have hh:0<2*(a+1):=by linarith
        have he:a*b=a*c+a*((1-a*c)/(2*(a+1))):=by unfold b;ring
        rw [he]
        have hdiv: a*((1-a*c)/(2*(a+1)))<1-a*c:=by
          rw [←mul_div_assoc]
          exact (div_lt_iff₀ hh).mpr (by nlinarith [mul_pos hGap (show 0<a+2 by linarith)])
        linarith
      have hAvail:= (available_card_ratio.comp (dense_minimum_atTop h)).eventually (gt_mem_nhds hb)
      filter_upwards [dense_construction_roster_nonempty h,hAvail,eventually_ge_atTop (1:ℕ)] with k hk hAv hk1
      obtain ⟨S,hS,hM⟩:=enumeratedm_attains k hk
      obtain ⟨hI,hCard⟩:=(irreducibleRoster_spec k S).mp hS
      have hSub:=irreducible_subset_available S hI (enumeratedm k) (by rw [hM])
      have hCardle: k≤(availableModuli (enumeratedm k)).card:=hCard.symm.le.trans (Finset.card_le_card hSub)
      have hk0:0<(k:ℝ):=by exact_mod_cast hk1
      have hm:0<(enumeratedm k:ℝ):=by
        have hSnon:=coverable_nonempty hI.1
        obtain ⟨n,hn⟩:=hSnon
        have hh:= (modulusMaximum_le_iff S (modulusMaximum S)).mp le_rfl n hn
        rw [hM]
        exact_mod_cast (show 0<modulusMaximum S by have h:=hI.1.1 n hn;omega)
      change ((availableModuli (enumeratedm k)).card:ℝ)/(enumeratedm k:ℝ)<b at hAv
      have hh: (k:ℝ)<b*(enumeratedm k:ℝ):=(show (k:ℝ)≤((availableModuli (enumeratedm k)).card:ℝ) by exact_mod_cast hCardle).trans_lt ((div_lt_iff₀ hm).mp hAv)
      apply (lt_div_iff₀ hk0).mpr
      have h1:a*(k:ℝ)≤a*(b*(enumeratedm k:ℝ)):=mul_le_mul_of_nonneg_left hh.le ha0
      have h2:(a*b)*(enumeratedm k:ℝ)<1*(enumeratedm k:ℝ):=mul_lt_mul_of_pos_right hab hm
      nlinarith
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
      exact (lt_of_not_ge ha0).trans_le (by positivity)
  · intro b hb
    have hb0:0<b:=(one_div_pos.mpr hc).trans hb
    have hbc:1/b<c:=(div_lt_iff₀ hb0).mpr (by have hh:=(div_lt_iff₀ hc).mp hb;nlinarith)
    let ε:=min (c/8) ((c-1/b)/4)
    have he:0<ε:=lt_min (by linarith) (by linarith)
    have hec:ε<c/4:=(min_le_left _ _).trans_lt (by linarith)
    let a:=c-2*ε
    have ha:0<a:=by unfold a;linarith
    have hab:1/b<a:=by unfold a;linarith [min_le_right (c/8) ((c-1/b)/4)]
    have hba:1/a<b:=(div_lt_iff₀ ha).mpr (by have hh:=(div_lt_iff₀ hb0).mp hab;nlinarith)
    have hδ:0<b-1/a:=by linarith
    have hK:∀ᶠ k:ℕ in atTop,(1/(b-1/a):ℝ)<k:=(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop _
    filter_upwards [dense_construction_inverse h ε he hec,hK,eventually_ge_atTop (1:ℕ)] with k hk hklarge hk1
    let x:=⌈(k:ℝ)/a⌉₊
    obtain ⟨S,hI,hCard,hM,_⟩:=hk
    have hm:enumeratedm k≤x:=(minOrZero_le _ _ (Finset.mem_image.mpr ⟨S,(irreducibleRoster_spec k S).mpr ⟨hI,hCard⟩,rfl⟩)).trans hM
    have hx:(x:ℝ)≤(k:ℝ)/a+1:=(Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg _) ha.le)).le
    have hk0:0<(k:ℝ):=by exact_mod_cast hk1
    apply (div_lt_iff₀ hk0).mpr
    have hh:1<(b-1/a)*(k:ℝ):=by have hlarge:=(div_lt_iff₀ hδ).mp hklarge;nlinarith
    have hEq:(k:ℝ)/a=(1/a)*(k:ℝ):=by ring
    rw [hEq] at hx
    linarith [show (enumeratedm k:ℝ)≤(x:ℝ) by exact_mod_cast hm]

theorem main_cutoff_reciprocal_ratio (h:DenseConstruction) :
    Tendsto (fun x:ℕ=>(enumeratedCutoffR x:ℝ)/Real.log (x:ℝ)) atTop (𝓝 (3/2-Real.log 2)) := by
  let c:=1-Real.log 2
  let r:=3/2-Real.log 2
  have hc:0<c:=density_constant_bounds.1
  apply tendsto_order.mpr
  constructor
  · intro b hb
    change b<r at hb
    let ε:=min (c/8) ((r-b)/2)
    have he:0<ε:=lt_min (by linarith) (by linarith)
    have hec:ε<c/2:=(min_le_left _ _).trans_lt (by linarith)
    have hgap:0<c/2-ε:=by linarith
    have hNat:=tendsto_natCast_atTop_atTop (R:=ℝ)
    filter_upwards [h ε he hec,hNat.eventually_ge_atTop (1/(c/2-ε)),eventually_ge_atTop (2:ℕ)] with x hGood hx hx2
    let k:=⌊(c/2)*(x:ℝ)⌋₊
    have hnon:0≤(c/2)*(x:ℝ):=by positivity
    have hklo:ε*(x:ℝ)≤k:=by
      have hh:=Nat.lt_floor_add_one ((c/2)*(x:ℝ))
      have hLarge:=(div_le_iff₀ hgap).mp hx
      change (c/2)*(x:ℝ)<(k:ℝ)+1 at hh
      nlinarith
    have hkhi:(k:ℝ)≤(c-ε)*(x:ℝ):=(Nat.floor_le hnon).trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    obtain ⟨S,hI,hCard,hMax,hW⟩:=hGood k hklo hkhi
    have hm:(reciprocalWeight S:ℝ)≤(enumeratedCutoffR x:ℝ):=by
      exact_mod_cast le_maxOrZero ((cutoffRoster x).image reciprocalWeight) (reciprocalWeight S)
        (Finset.mem_image.mpr ⟨S,(cutoffRoster_spec x S).mpr ⟨hI,(modulusMaximum_le_iff S x).mpr hMax⟩,rfl⟩)
    have hL:0<Real.log (x:ℝ):=Real.log_pos (by exact_mod_cast (show 1<x by omega))
    change (r-ε)*Real.log (x:ℝ)≤(reciprocalWeight S:ℝ) at hW
    apply (lt_div_iff₀ hL).mpr
    exact (mul_lt_mul_of_pos_right (show b<r-ε by linarith [min_le_right (c/8) ((r-b)/2)]) hL).trans_le (hW.trans hm)
  · intro b hb
    have hAv:=available_mass_ratio.eventually (gt_mem_nhds hb)
    filter_upwards [hAv,eventually_ge_atTop (2:ℕ)] with x hA hx
    have hL:0<Real.log (x:ℝ):=Real.log_pos (by exact_mod_cast (show 1<x by omega))
    classical
    have hUpper:(enumeratedCutoffR x:ℝ)≤reciprocalMass (availableModuli x):=by
      by_cases hn:((cutoffRoster x).image reciprocalWeight).Nonempty
      · obtain ⟨S,hS,he⟩:=Finset.mem_image.mp (maxOrZero_mem _ hn)
        change reciprocalWeight S=enumeratedCutoffR x at he
        rw [←he,←reciprocalMass_eq_weight]
        exact reciprocalMass_mono (cutoff_roster_subset_available x S hS)
      · have hz:enumeratedCutoffR x=0:=by rw [enumeratedCutoffR,Finset.not_nonempty_iff_eq_empty.mp hn];simp [maxOrZero]
        rw [hz,Rat.cast_zero]
        unfold reciprocalMass
        positivity
    exact (div_le_div_of_nonneg_right hUpper hL.le).trans_lt hA

theorem main_reciprocal_equivalent (h:DenseConstruction) :
    (fun k:ℕ=>(enumeratedR k:ℝ)) ~[atTop] (fun k:ℕ=>(3/2-Real.log 2)*Real.log (k:ℝ)) := by
  have hr:0<3/2-Real.log 2:=by linarith [density_constant_bounds.1]
  have hh:∀ᶠ k:ℕ in atTop,(3/2-Real.log 2)*Real.log (k:ℝ)≠0:=by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with k hk
    exact mul_ne_zero hr.ne' (Real.log_pos (by exact_mod_cast (show 1<k by omega))).ne'
  apply (Asymptotics.isEquivalent_iff_tendsto_one hh).mpr
  have ht:=(main_reciprocal_ratio h).div_const (3/2-Real.log 2)
  rw [div_self hr.ne'] at ht
  exact ht.congr' (Filter.Eventually.of_forall (fun k=>by
    change (enumeratedR k:ℝ)/Real.log (k:ℝ)/(3/2-Real.log 2)=(enumeratedR k:ℝ)/((3/2-Real.log 2)*Real.log (k:ℝ))
    rw [div_div,mul_comm]))

theorem main_minimum_equivalent (h:DenseConstruction) :
    (fun k:ℕ=>(enumeratedm k:ℝ)) ~[atTop] (fun k:ℕ=>(k:ℝ)/(1-Real.log 2)) := by
  have hc:=density_constant_bounds.1
  have hh:∀ᶠ k:ℕ in atTop,(k:ℝ)/(1-Real.log 2)≠0:=by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
    exact div_ne_zero (by exact_mod_cast (show k≠0 by omega)) hc.ne'
  apply (Asymptotics.isEquivalent_iff_tendsto_one hh).mpr
  have ht:=(main_minimum_ratio h).const_mul (1-Real.log 2)
  have he:(1-Real.log 2)*(1/(1-Real.log 2))=1:=by field_simp
  rw [he] at ht
  exact ht.congr' (Filter.Eventually.of_forall (fun k=>by
    change (1-Real.log 2)*((enumeratedm k:ℝ)/(k:ℝ))=(enumeratedm k:ℝ)/((k:ℝ)/(1-Real.log 2))
    rw [div_div_eq_mul_div,←mul_div_assoc,mul_comm]))

theorem main_cutoff_equivalent (h:DenseConstruction) :
    (fun x:ℕ=>(enumeratedCutoffR x:ℝ)) ~[atTop] (fun x:ℕ=>(3/2-Real.log 2)*Real.log (x:ℝ)) := by
  have hr:0<3/2-Real.log 2:=by linarith [density_constant_bounds.1]
  have hh:∀ᶠ x:ℕ in atTop,(3/2-Real.log 2)*Real.log (x:ℝ)≠0:=by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with x hx
    exact mul_ne_zero hr.ne' (Real.log_pos (by exact_mod_cast (show 1<x by omega))).ne'
  apply (Asymptotics.isEquivalent_iff_tendsto_one hh).mpr
  have ht:=(main_cutoff_reciprocal_ratio h).div_const (3/2-Real.log 2)
  rw [div_self hr.ne'] at ht
  exact ht.congr' (Filter.Eventually.of_forall (fun x=>by
    change (enumeratedCutoffR x:ℝ)/Real.log (x:ℝ)/(3/2-Real.log 2)=(enumeratedCutoffR x:ℝ)/((3/2-Real.log 2)*Real.log (x:ℝ))
    rw [div_div,mul_comm]))

end Erdos1189
