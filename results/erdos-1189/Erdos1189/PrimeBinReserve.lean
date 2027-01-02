module
public import Erdos1189.PrimeBinEventual
public import Erdos1189.SupplyPrimeLoss
public import Erdos1189.ReservedBandChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open Finset Filter
open scoped Topology

/-- The exact reserved prime labels removed from every small and large
bin: both fixed control intervals and every actual optional interval,
including the last sqrt(x/log x) band. -/
noncomputable def actualBinReserve (x a b:ℝ) (L:List ℝ) : Finset ℕ :=
  optionalBand (x^a)∪optionalBand (x^b)∪(reservedPrimeLabels x L).toFinset

theorem primeBinReciprocal_union_le (A B:Finset ℕ) :
    primeBinReciprocal (A∪B)≤primeBinReciprocal A+primeBinReciprocal B := by
  have he:A∪B=A∪(B\A):=by
    ext p
    by_cases hp:p∈A
    · simp [hp]
    · simp [hp]
  rw [he]
  have hd:Disjoint A (B\A):=disjoint_left.mpr (fun p hp hq=>(mem_sdiff.mp hq).2 hp)
  unfold primeBinReciprocal
  rw [sum_union hd]
  exact add_le_add_right (primeBinReciprocal_mono (sdiff_subset : B\A⊆B)) _

theorem optionalBand_reciprocal_tendsto :
    Tendsto (fun x:ℝ=>primeBinReciprocal (optionalBand x)) atTop (𝓝 0) := by
  have ht:Tendsto (fun x:ℝ=>x/2) atTop atTop:=tendsto_id.atTop_div_const (by norm_num)
  apply ((supply_fixed_ratio_prime_tendsto 2 (by norm_num)).comp ht).congr'
  filter_upwards [] with x
  unfold optionalBand primeBinReciprocal
  change (∑ p∈primeListInterval (x/2) (2*(x/2)),(p:ℝ)⁻¹)=∑ p∈primeListInterval (x/2) x,1/(p:ℝ)
  rw [show 2*(x/2)=x by ring]
  simp only [one_div]

theorem reservedPrimeLabels_reciprocal_tendsto (L:List ℝ) (hL:∀ d∈L,0<d) :
    Tendsto (fun x:ℝ=>primeBinReciprocal (reservedPrimeLabels x L).toFinset) atTop (𝓝 0) := by
  induction L with
  | nil=>
    apply (optionalBand_reciprocal_tendsto.comp finalBandEndpoint_atTop).congr'
    filter_upwards [] with x
    simp [reservedPrimeLabels]
  | cons d ds ih=>
    have hd:0<d:=hL d List.mem_cons_self
    have hds:∀ a∈ds,0<a:=fun a ha=>hL a (List.mem_cons_of_mem _ ha)
    have h1:=optionalBand_reciprocal_tendsto.comp (tendsto_rpow_atTop hd)
    have h2:=ih hds
    have h3:=h1.add h2
    simp only [zero_add] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
      (Eventually.of_forall (fun x=>primeBinReciprocal_nonneg _))
      (Eventually.of_forall (fun x=>by
        simp only [reservedPrimeLabels,List.toFinset_append,Finset.sort_toFinset]
        exact primeBinReciprocal_union_le _ _))

/-- The exact reserved labels lost by the construction have o(1)
reciprocal sum. No assumption about a separate artificial reserve. -/
theorem actualBinReserve_reciprocal_tendsto (a b:ℝ) (L:List ℝ)
    (ha:0<a) (hb:0<b) (hL:∀ d∈L,0<d) :
    Tendsto (fun x:ℝ=>primeBinReciprocal (actualBinReserve x a b L)) atTop (𝓝 0) := by
  have h1:=optionalBand_reciprocal_tendsto.comp (tendsto_rpow_atTop ha)
  have h2:=optionalBand_reciprocal_tendsto.comp (tendsto_rpow_atTop hb)
  have h3:=reservedPrimeLabels_reciprocal_tendsto L hL
  have h4: Tendsto (fun x:ℝ=>primeBinReciprocal (optionalBand (x^a))+
      primeBinReciprocal (optionalBand (x^b))+primeBinReciprocal (reservedPrimeLabels x L).toFinset) atTop (𝓝 0):=by
    simpa only [zero_add,Function.comp_apply] using (h1.add h2).add h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
    (Eventually.of_forall (fun x=>primeBinReciprocal_nonneg _))
    (Eventually.of_forall (fun x=>by
      unfold actualBinReserve
      exact (primeBinReciprocal_union_le _ _).trans
        (add_le_add_left (primeBinReciprocal_union_le _ _) _)))

end Erdos1189
