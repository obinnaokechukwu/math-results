module
public import Erdos1189.DensityLowerNumeric
public import Erdos1189.DensityUpper
public import Erdos1189.CutoffPartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open Filter Finset
open scoped Topology BigOperators

/-- Finite readback of the actual tuple selection and optional subset
count. All quantities are finite and independently checkable; this
is not a limit assumption. The physical constructor supplies exactly
these data (one index per original tuple). -/
structure DensityCountReceipt (x k M:ℕ) (δ:ℝ) where
  n : ℕ
  v : Fin n→ℕ
  u : Fin n→ℕ
  ξ : ℝ
  fraction_nonneg : 0≤ξ
  fraction_le_one : ξ≤1
  capacity : ∀ i,u i≤v i
  synchronized : ∀ i, |(u i:ℝ)-ξ*(v i:ℝ)|≤1
  capacity_error : |(∑ i:Fin n,(v i:ℝ))/(x:ℝ)-(1-Real.log 2)|≤δ
  tuple_error : (n:ℝ)/(x:ℝ)≤δ
  size_error : |(∑ i:Fin n,(u i:ℝ))/(x:ℝ)-(k:ℝ)/(x:ℝ)|≤δ
  actual_count : (∏ i:Fin n,(v i).choose (u i))≤M

/-- Convert the physical finite receipts and actual upper counting
bound into the stated density limit. One must still construct the
receipts for each tolerance in the original integer model. -/
theorem density_profile_of_receipts (F:ℕ→Finset (Finset ℕ)) (hF:∀ x,F x⊆cutoffRoster x)
    (hReceipt:∀ δ:ℝ,0<δ→∀ k:ℕ→ℕ,∀ t:ℝ,0<t→t<1-Real.log 2→
      Tendsto (fun x:ℕ=>(k x:ℝ)/(x:ℝ)) atTop (𝓝 t)→
      ∀ᶠ x:ℕ in atTop,Nonempty (DensityCountReceipt x (k x)
        ((F x).filter (fun S=>S.card=k x)).card δ)) : CutoffDensityProfile F := by
  intro k t ht htc hk
  let c:=1-Real.log 2
  have hc:0<c:=density_constant_bounds.1
  have hc1:c≤1:=density_constant_bounds.2.le
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨δ,hδ,hNum⟩:=density_lower_numeric c t a hc hc1 ht htc ha
    filter_upwards [hReceipt δ hδ k t ht htc hk, (Metric.tendsto_nhds.mp hk) δ hδ,
      eventually_gt_atTop (0:ℕ)] with x hx hClose hx0
    obtain ⟨C⟩:=hx
    rw [Real.dist_eq] at hClose
    have hN:((univ:Finset (Fin C.n)).card:ℝ)/(x:ℝ)≤δ:=by simpa using C.tuple_error
    exact hNum univ C.v C.u C.ξ (x:ℝ) (k x) _ (by exact_mod_cast hx0)
      C.fraction_nonneg C.fraction_le_one (fun i _=>C.capacity i) (fun i _=>C.synchronized i)
      C.capacity_error hN hClose.le C.size_error C.actual_count
  · exact fun a ha=>density_upper_eventual F hF k t ht htc hk a ha

/-- Transfer the high-weight receipts to the unrestricted family by
actual finite inclusion, preserving exactly the same independent
physical choices. -/
def DensityCountReceipt.enlarge {x k M M':ℕ} {δ:ℝ}
    (C:DensityCountReceipt x k M δ) (h:M≤M') : DensityCountReceipt x k M' δ where
  n:=C.n
  v:=C.v
  u:=C.u
  ξ:=C.ξ
  fraction_nonneg:=C.fraction_nonneg
  fraction_le_one:=C.fraction_le_one
  capacity:=C.capacity
  synchronized:=C.synchronized
  capacity_error:=C.capacity_error
  tuple_error:=C.tuple_error
  size_error:=C.size_error
  actual_count:=C.actual_count.trans h

theorem unrestricted_density_profile_of_high_receipts
    (γ:ℝ) (hReceipt:∀ δ:ℝ,0<δ→∀ k:ℕ→ℕ,∀ t:ℝ,0<t→t<1-Real.log 2→
      Tendsto (fun x:ℕ=>(k x:ℝ)/(x:ℝ)) atTop (𝓝 t)→
      ∀ᶠ x:ℕ in atTop,Nonempty (DensityCountReceipt x (k x)
        ((highCutoffRoster x γ).filter (fun S=>S.card=k x)).card δ)) :
    CutoffDensityProfile cutoffRoster:=by
  apply density_profile_of_receipts _ (fun _=>Subset.rfl)
  intro δ hδ k t ht htc hk
  filter_upwards [hReceipt δ hδ k t ht htc hk] with x hx
  obtain ⟨C⟩:=hx
  exact ⟨C.enlarge (card_le_card (filter_subset_filter _ (filter_subset _ _)))⟩

end Erdos1189
