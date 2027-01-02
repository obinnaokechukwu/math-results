module
public import Erdos1189.FiniteProductMass
public import Erdos1189.DigitModel
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- The actual number of compatible retained labelled patterns; the
row roster is already restricted to the specified large prime part. -/
noncomputable def matchingPatternCount {ι ρ:Type*} [Fintype ρ]
    {p:ι → ℕ} (support:ρ → Finset ι) (a:ρ → Word p) (w:Word p) : ℝ := by
  classical
  exact ∑ r:ρ,if RowHits support a r w then 1 else 0

theorem matchingPatternCount_pow {ι ρ:Type*} [Fintype ρ]
    {p:ι → ℕ} (support:ρ → Finset ι) (a:ρ → Word p) (w:Word p) (m:ℕ) :
    matchingPatternCount support a w ^ m =
      ∑ f:Fin m → ρ,if (∀ i,RowHits support a (f i) w) then 1 else 0 := by
  classical
  unfold matchingPatternCount
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro f _
  by_cases h:∀ i,RowHits support a (f i) w
  · simp [h]
  · obtain ⟨i,hi⟩:=not_forall.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The actual tuple event is either impossible (inconsistent
prescriptions) or is exactly the cylinder on the union of its
distinct prime coordinates. -/
theorem patternTuple_event_bound {ι ρ:Type*} [Fintype ι] [DecidableEq ι]
    {p:ι → ℕ} (support:ρ → Finset ι) (a:ρ → Word p)
    (μ:∀ i,Fin (p i) → ℝ) (hμ:∀ i,∑ x:Fin (p i),μ i x=1)
    (hpos:∀ i x,0≤μ i x) (u:ι → ℝ) (hu:∀ i x,μ i x≤u i)
    {m:ℕ} (f:Fin m → ρ) :
    (∑ w:Word p,if (∀ i,RowHits support a (f i) w) then
      finiteProductMass μ w else 0) ≤
      ∏ q∈Finset.univ.biUnion (fun i=>support (f i)),u q := by
  classical
  let S := Finset.univ.biUnion (fun i=>support (f i))
  have hnon:∀ q, q∈S → 0≤u q := by
    intro q hq
    obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp hq
    exact (hpos q (a (f i) q)).trans (hu q _)
  by_cases he:∃ v:Word p,∀ i,RowHits support a (f i) v
  · obtain ⟨v,hv⟩:=he
    have hiff (w:Word p): (∀ i,RowHits support a (f i) w) ↔
        ∀ q∈S,w q=v q := by
      constructor
      · intro hw q hq
        obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp hq
        exact (hw i q hi).trans (hv i q hi).symm
      · intro hw i q hq
        exact (hw q (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hq⟩)).trans (hv i q hq)
    calc
      _ = finiteCylinderMass μ S v := by
        unfold finiteCylinderMass
        apply Finset.sum_congr rfl
        intro w _
        by_cases hw:∀ i,RowHits support a (f i) w
        · rw [ite_eq_left hw,ite_eq_left ((hiff w).mp hw)]
        · rw [ite_eq_right hw,ite_eq_right (fun h=>hw ((hiff w).mpr h))]
      _ = ∏ q∈S,μ q (v q) := finiteCylinderMass_eq μ S v hμ
      _ ≤ ∏ q∈S,u q :=
        Finset.prod_le_prod₀ (fun q _=>hpos q (v q)) (fun q _=>hu q (v q))
  · have hz (w:Word p):¬∀ i,RowHits support a (f i) w := fun h=>he ⟨w,h⟩
    simp only [hz,ite_false,Finset.sum_const_zero]
    exact Finset.prod_nonneg hnon

/-- Exact expansion of the conditional high moment before any large
symbols are chosen, bounding each ordered tuple of labelled rows
by one probability factor for each distinct small prime. -/
theorem patternMoment_bound {ι ρ:Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]
    {p:ι → ℕ} (support:ρ → Finset ι) (a:ρ → Word p)
    (μ:∀ i,Fin (p i) → ℝ) (hμ:∀ i,∑ x:Fin (p i),μ i x=1)
    (hpos:∀ i x,0≤μ i x) (u:ι → ℝ) (hu:∀ i x,μ i x≤u i) (m:ℕ) :
    (∑ w:Word p,finiteProductMass μ w*matchingPatternCount support a w^m) ≤
      ∑ f:Fin m → ρ,∏ q∈Finset.univ.biUnion (fun i=>support (f i)),u q := by
  classical
  calc
    _ = ∑ w:Word p,∑ f:Fin m → ρ,
        if (∀ i,RowHits support a (f i) w) then finiteProductMass μ w else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      rw [matchingPatternCount_pow,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      by_cases h:∀ i,RowHits support a (f i) w <;> simp [h]
    _ = ∑ f:Fin m → ρ,∑ w:Word p,
        if (∀ i,RowHits support a (f i) w) then finiteProductMass μ w else 0 :=
      Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum (fun f _=>patternTuple_event_bound support a μ hμ hpos u hu f)

end Erdos1189
