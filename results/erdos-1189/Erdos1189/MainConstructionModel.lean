module
public import Erdos1189.CutoffCountingModel
public import Erdos1189.AvailableCardError
public import Erdos1189.MaximumReciprocalUpper
public import Erdos1189.IntegralGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter
open scoped Topology

/-- The precise simultaneous density/weight construction. This is a
proposition, discharged by the actual table and multiplier construction
before the manuscript's main theorem is exported. -/
def DenseConstruction : Prop :=
  ∀ ε:ℝ,0<ε→ε<(1-Real.log 2)/2→∀ᶠ x:ℕ in atTop,
    ∀ k:ℕ, ε*(x:ℝ)≤(k:ℝ)→(k:ℝ)≤(1-Real.log 2-ε)*(x:ℝ)→
      ∃ S:Finset ℕ,Irreducible S∧S.card=k∧(∀ n∈S,n≤x)∧
        (3/2-Real.log 2-ε)*Real.log (x:ℝ)≤(reciprocalWeight S:ℝ)

theorem density_constant_bounds : 0<1-Real.log 2 ∧ 1-Real.log 2<1 := by
  constructor
  · linarith [Real.log_lt_sub_one_of_pos (by norm_num:(0:ℝ)<2) (by norm_num)]
  · linarith [Real.log_pos (by norm_num:(1:ℝ)<2)]

theorem available_card_ratio :
    Tendsto (fun x:ℕ=>((availableModuli x).card:ℝ)/(x:ℝ)) atTop (𝓝 (1-Real.log 2)) := by
  obtain ⟨C,hC,h⟩:=availableModuli_card_error
  have hLog:Tendsto (fun x:ℕ=>Real.log (x:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht:Tendsto (fun x:ℕ=>C/Real.log (x:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop hLog
  rw [Metric.tendsto_nhds] at ht ⊢
  intro ε he
  filter_upwards [ht ε he,eventually_ge_atTop (4:ℕ)] with x hx hx4
  have hx0:0<(x:ℝ):=by exact_mod_cast (show 0<x by omega)
  have hlog:0<Real.log (x:ℝ):=Real.log_pos (by exact_mod_cast (show 1<x by omega))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hC hlog.le)] at hx
  rw [Real.dist_eq]
  have hEq: ((availableModuli x).card:ℝ)/(x:ℝ)-(1-Real.log 2)=
      (((availableModuli x).card:ℝ)-(1-Real.log 2)*(x:ℝ))/(x:ℝ):=by field_simp
  rw [hEq,abs_div,abs_of_pos hx0]
  refine (div_le_div_of_nonneg_right (h x hx4) hx0.le).trans_lt ?_
  simpa only [mul_div_assoc] using (show (C*(x:ℝ)/Real.log (x:ℝ))/(x:ℝ)<ε by
    have heq:(C*(x:ℝ)/Real.log (x:ℝ))/(x:ℝ)=C/Real.log (x:ℝ):=by field_simp
    rwa [heq])

theorem available_mass_ratio :
    Tendsto (fun x:ℕ=>reciprocalMass (availableModuli x)/Real.log (x:ℝ)) atTop (𝓝 (3/2-Real.log 2)) := by
  obtain ⟨C,hC,h⟩:=availableModuli_mass_error
  have hLog:Tendsto (fun x:ℕ=>Real.log (x:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht:Tendsto (fun x:ℕ=>C/Real.log (x:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop hLog
  rw [Metric.tendsto_nhds] at ht ⊢
  intro ε he
  filter_upwards [ht ε he,eventually_ge_atTop (4:ℕ)] with x hx hx4
  have hx0:0<Real.log (x:ℝ):=Real.log_pos (by exact_mod_cast (show 1<x by omega))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hC hx0.le)] at hx
  rw [Real.dist_eq]
  have hEq:reciprocalMass (availableModuli x)/Real.log (x:ℝ)-(3/2-Real.log 2)=
      (reciprocalMass (availableModuli x)-(3/2-Real.log 2)*Real.log (x:ℝ))/Real.log (x:ℝ):=by field_simp
  rw [hEq,abs_div,abs_of_pos hx0]
  exact (div_le_div_of_nonneg_right (h x hx4) hx0.le).trans_lt hx

/-- A prescribed size k is realized at the actual integer ceiling k/a
for any fixed interior density a=c−2ε. -/
theorem dense_construction_inverse (h:DenseConstruction) (ε:ℝ) (he:0<ε)
    (hec:ε<(1-Real.log 2)/4) : ∀ᶠ k:ℕ in atTop,
    let x:=⌈(k:ℝ)/(1-Real.log 2-2*ε)⌉₊
    ∃ S:Finset ℕ,Irreducible S∧S.card=k∧modulusMaximum S≤x∧
      (3/2-Real.log 2-ε)*Real.log (x:ℝ)≤(reciprocalWeight S:ℝ) := by
  let a:=1-Real.log 2-2*ε
  have ha:0<a:=by unfold a;linarith
  have hea:ε<a:=by unfold a;linarith
  have he2:ε<(1-Real.log 2)/2:=by linarith
  have hNat:Tendsto (fun k:ℕ=>(k:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hx:Tendsto (fun k:ℕ=>⌈(k:ℝ)/a⌉₊) atTop atTop:=tendsto_nat_ceil_atTop.comp (hNat.atTop_div_const ha)
  filter_upwards [hx (h ε he he2),hNat.eventually_ge_atTop (ε/(1-ε/a))] with k hGood hk
  let x:=⌈(k:ℝ)/a⌉₊
  have hxLo:(k:ℝ)/a≤(x:ℝ):=Nat.le_ceil _
  have hxHi:(x:ℝ)≤(k:ℝ)/a+1:=(Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg _) ha.le)).le
  have hka:(k:ℝ)≤a*x:=by have hh:=(div_le_iff₀ ha).mp hxLo;nlinarith
  have hδ:0<1-ε/a:=sub_pos.mpr ((div_lt_iff₀ ha).mpr (by simpa only [one_mul] using hea))
  have heK := (div_le_iff₀ hδ).mp hk
  have hlo:ε*(x:ℝ)≤k:=by
    calc
      _≤ε*((k:ℝ)/a+1):=mul_le_mul_of_nonneg_left hxHi he.le
      _=ε+(k:ℝ)*(ε/a):=by ring
      _≤_:=by rw [mul_sub,mul_one] at heK;linarith
  have hhi:(k:ℝ)≤(1-Real.log 2-ε)*x:=by
    apply hka.trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    unfold a
    linarith
  obtain ⟨S,hI,hCard,hMax,hW⟩:=hGood k hlo hhi
  exact ⟨S,hI,hCard,(modulusMaximum_le_iff S x).mpr hMax,hW⟩

theorem dense_construction_roster_nonempty (h:DenseConstruction) : ∀ᶠ k:ℕ in atTop,
    (irreducibleRoster k).Nonempty := by
  let ε:ℝ:=(1-Real.log 2)/8
  have hc:=density_constant_bounds.1
  filter_upwards [dense_construction_inverse h ε (by unfold ε;linarith) (by unfold ε;linarith)] with k hk
  obtain ⟨S,hI,hCard,_,_⟩:=hk
  exact ⟨S,(irreducibleRoster_spec k S).mpr ⟨hI,hCard⟩⟩

theorem enumeratedm_attains (k:ℕ) (h:(irreducibleRoster k).Nonempty) :
    ∃ S∈irreducibleRoster k,enumeratedm k=modulusMaximum S := by
  obtain ⟨S,hS⟩:=h
  obtain ⟨T,hT,he⟩:=Finset.mem_image.mp (minOrZero_mem ((irreducibleRoster k).image modulusMaximum)
    ⟨_,Finset.mem_image.mpr ⟨S,hS,rfl⟩⟩)
  exact ⟨T,hT,he.symm⟩

theorem dense_minimum_atTop (h:DenseConstruction) : Tendsto enumeratedm atTop atTop := by
  apply tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [dense_construction_roster_nonempty h] with k hk
  obtain ⟨S,hS,hEq⟩:=enumeratedm_attains k hk
  obtain ⟨hI,hCard⟩:=(irreducibleRoster_spec k S).mp hS
  have hSub:S⊆Finset.Icc 2 (enumeratedm k):=fun n hn=>Finset.mem_Icc.mpr
    ⟨hI.1.1 n hn,(modulusMaximum_le_iff S _).mp (by rw [hEq]) n hn⟩
  have hC:=Finset.card_le_card hSub
  rw [hCard,Nat.card_Icc] at hC
  change k≤enumeratedm k
  omega

end Erdos1189
