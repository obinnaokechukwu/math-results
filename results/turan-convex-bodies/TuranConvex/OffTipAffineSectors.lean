module
public import TuranConvex.CreasedPinnedGeometry
public import Mathlib.MeasureTheory.Constructions.Pi

import all TuranConvex.CreasedPinnedGeometry

/-! # Disjoint affine sectors of the physical off-tip branches -/

public section
open Filter MeasureTheory
open scoped Topology
namespace TuranConvex

private def offTipScalarCell (dist : Bool) (a : ℝ) (s : Fin 4) : Set ℝ :=
  if dist then ![Set.Iio (-a),Set.Ico (-a) 0,Set.Ico 0 a,Set.Ici a] s
  else ![Set.Iio 0,Set.Ici 0,∅,∅] s

private def offTipScalarSlope (dist : Bool) (s : Fin 4) : ℝ :=
  if dist then ![-2,-1,1,2] s else ![-1,1,0,0] s

private def offTipScalarShift (dist : Bool) (a : ℝ) (s : Fin 4) : ℝ :=
  if dist then ![-a,0,0,-a] s else 0

private noncomputable def offTipScalarLabel (dist : Bool) (a x : ℝ) : Fin 4 :=
  if dist then
    if x < -a then 0 else if x < 0 then 1 else if x < a then 2 else 3
  else if x < 0 then 0 else 1

private theorem offTipScalarCell_measurable (dist : Bool) (a : ℝ) (s : Fin 4) :
    MeasurableSet (offTipScalarCell dist a s) := by
  cases dist <;> fin_cases s <;> simp [offTipScalarCell,measurableSet_Iio,measurableSet_Ici,measurableSet_Ico]

private theorem offTipScalarCell_iff (dist : Bool) (a x : ℝ) (ha : 0 < a) (s : Fin 4) :
    x ∈ offTipScalarCell dist a s ↔ offTipScalarLabel dist a x = s := by
  cases dist
  · by_cases hz : x < 0
    · fin_cases s <;> simp [offTipScalarCell,offTipScalarLabel,hz,not_le.mpr hz]
    · fin_cases s <;> simp [offTipScalarCell,offTipScalarLabel,hz,le_of_not_gt hz]
  · by_cases hm : x < -a
    · have hz : x < 0 := by linarith
      have hp : x < a := by linarith
      fin_cases s <;> simp [offTipScalarCell,offTipScalarLabel,hm,hz,hp,
        not_le.mpr hm,not_le.mpr hz,not_le.mpr hp]
    · have hl : -a ≤ x := le_of_not_gt hm
      by_cases hz : x < 0
      · have hp : x < a := hz.trans ha
        fin_cases s <;> simp [offTipScalarCell,offTipScalarLabel,hm,hz,hp,hl,
          not_le.mpr hz,not_le.mpr hp]
      · have hz' : 0 ≤ x := le_of_not_gt hz
        by_cases hp : x < a
        · fin_cases s <;> simp [offTipScalarCell,offTipScalarLabel,hm,hz,hp,hl,hz',not_le.mpr hp]
        · have hp' : a ≤ x := le_of_not_gt hp
          fin_cases s <;> simp [offTipScalarCell,offTipScalarLabel,hm,hz,hp,hl,hz',hp']

private theorem offTipScalarCell_value (dist : Bool) (a x : ℝ) (ha : 0 < a) (s : Fin 4)
    (hx : x ∈ offTipScalarCell dist a s) :
    offTipScalarSlope dist s * x + offTipScalarShift dist a s = creaseOneCoordinate dist a x := by
  cases dist <;> fin_cases s <;> simp [offTipScalarCell] at hx
  · simp [offTipScalarSlope,offTipScalarShift,creaseOneCoordinate,abs_of_neg hx]
  · simp [offTipScalarSlope,offTipScalarShift,creaseOneCoordinate,abs_of_nonneg hx]
  · have hx₀ : x < 0 := by linarith
    have hmax : 0 ≤ -x-a := by linarith
    simp [offTipScalarSlope,offTipScalarShift,creaseOneCoordinate,abs_of_neg hx₀,max_eq_left hmax]
    ring
  · have hmax : -x-a ≤ 0 := by linarith [hx.1]
    simp [offTipScalarSlope,offTipScalarShift,creaseOneCoordinate,abs_of_neg hx.2,max_eq_right hmax]
  · have hmax : x-a ≤ 0 := by linarith [hx.2]
    simp [offTipScalarSlope,offTipScalarShift,creaseOneCoordinate,abs_of_nonneg hx.1,max_eq_right hmax]
  · have hx₀ : 0 ≤ x := by linarith
    have hmax : 0 ≤ x-a := by linarith
    simp [offTipScalarSlope,offTipScalarShift,creaseOneCoordinate,abs_of_nonneg hx₀,max_eq_left hmax]
    ring

private theorem offTipScalarCell_closure_value (dist : Bool) (a x : ℝ) (ha : 0 < a) (s : Fin 4)
    (hx : x ∈ closure (offTipScalarCell dist a s)) :
    offTipScalarSlope dist s * x + offTipScalarShift dist a s = creaseOneCoordinate dist a x := by
  have hc : Continuous (creaseOneCoordinate dist a) := by
    cases dist
    · have he : creaseOneCoordinate false a = fun x : ℝ ↦ |x| := by
        funext x
        simp [creaseOneCoordinate]
      rw [he]
      exact continuous_abs
    · have he : creaseOneCoordinate true a = fun x : ℝ ↦ |x| + max (|x|-a) 0 := by
        funext x
        simp [creaseOneCoordinate]
      rw [he]
      exact continuous_abs.add ((continuous_abs.sub continuous_const).max continuous_const)
  have hl : Continuous (fun x : ℝ ↦ offTipScalarSlope dist s * x + offTipScalarShift dist a s) :=
    (continuous_const.mul continuous_id).add continuous_const
  exact closure_minimal (fun x h ↦ offTipScalarCell_value dist a x ha s h)
    (isClosed_eq hl hc) hx

/-- With the crease coordinates other than t,z as a finite y product, choose
actual finite measurable fixed sectors on one open y box about y₀. Every
sector branch has the true crease value at its incident center, whether or
not the half-open convention puts y₀ into that particular sector. -/
theorem offTip_creaseProduct_affineSectors {ι : Type*} [Fintype ι]
    (dist : ι → Bool) (a : ℝ) (ha : 0 < a) (y₀ : ι → ℝ) :
    ∃ (N : ℕ) (l r : ι → ℝ) (D : Fin N → Set (ι → ℝ))
      (slope shift : Fin N → ι → ℝ),
      let U := Set.pi Set.univ (fun i ↦ Set.Ioo (l i) (r i))
      y₀ ∈ U ∧
      (∀ σ, MeasurableSet (D σ) ∧ D σ ⊆ U) ∧
      (∀ σ τ, σ ≠ τ → Disjoint (D σ) (D τ)) ∧
      (U ⊆ ⋃ σ, D σ) ∧
      (∀ σ i, slope σ i * y₀ i + shift σ i = creaseOneCoordinate (dist i) a (y₀ i)) ∧
      (∀ σ y, y ∈ D σ → ∀ i,
        slope σ i * y i + shift σ i = creaseOneCoordinate (dist i) a (y i)) := by
  classical
  let I (i : ι) (s : Fin 4) := offTipScalarCell (dist i) a s
  let V (i : ι) (s : Fin 4) : Set ℝ :=
    if y₀ i ∈ closure (I i s) then Set.univ else (closure (I i s))ᶜ
  let O (i : ι) := ⋂ s : Fin 4, V i s
  have hO₀ (i : ι) : y₀ i ∈ O i := by
    apply Set.mem_iInter.2
    intro s
    by_cases hs : y₀ i ∈ closure (I i s)
    · simp only [V,ite_eq_left hs,Set.mem_univ]
    · simpa only [V,ite_eq_right hs,Set.mem_compl_iff] using hs
  have hO (i : ι) : IsOpen (O i) := by
    apply isOpen_iInter_of_finite
    intro s
    by_cases hs : y₀ i ∈ closure (I i s)
    · simpa only [V,ite_eq_left hs] using (isOpen_univ : IsOpen (Set.univ : Set ℝ))
    · simpa only [V,ite_eq_right hs] using (isClosed_closure (s := I i s)).isOpen_compl
  choose l r h₀ hlr using fun i ↦ mem_nhds_iff_exists_Ioo_subset.mp ((hO i).mem_nhds (hO₀ i))
  let U := Set.pi Set.univ (fun i ↦ Set.Ioo (l i) (r i))
  let Good := {η : ι → Fin 4 // ∀ i, y₀ i ∈ closure (I i (η i))}
  let N := Fintype.card Good
  let E : Fin N ≃ Good := (Fintype.equivFin Good).symm
  let D (σ : Fin N) : Set (ι → ℝ) := U ∩ Set.pi Set.univ (fun i ↦ I i ((E σ).1 i))
  let slope (σ : Fin N) (i : ι) := offTipScalarSlope (dist i) ((E σ).1 i)
  let shift (σ : Fin N) (i : ι) := offTipScalarShift (dist i) a ((E σ).1 i)
  have hU : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  refine ⟨N,l,r,D,slope,shift,?_,?_,?_,?_,?_,?_⟩
  · exact fun i _ ↦ h₀ i
  · intro σ
    refine ⟨hU.measurableSet.inter (MeasurableSet.pi Set.finite_univ.countable ?_),Set.inter_subset_left⟩
    exact fun i _ ↦ offTipScalarCell_measurable (dist i) a ((E σ).1 i)
  · intro σ τ hne
    refine Set.disjoint_left.2 fun y hσ hτ ↦ hne (E.injective (Subtype.ext (funext fun i ↦ ?_)))
    have h1 := (offTipScalarCell_iff (dist i) a (y i) ha ((E σ).1 i)).1
      (hσ.2 i (Set.mem_univ _))
    have h2 := (offTipScalarCell_iff (dist i) a (y i) ha ((E τ).1 i)).1
      (hτ.2 i (Set.mem_univ _))
    exact h1.symm.trans h2
  · intro y hy
    let label (i : ι) := offTipScalarLabel (dist i) a (y i)
    have hy_i (i : ι) : y i ∈ I i (label i) :=
      (offTipScalarCell_iff (dist i) a (y i) ha (label i)).2 rfl
    have hGood : ∀ i, y₀ i ∈ closure (I i (label i)) := by
      intro i
      by_contra hn
      have hou := Set.mem_iInter.mp (hlr i (hy i (Set.mem_univ _))) (label i)
      have hnot : y i ∉ closure (I i (label i)) := by
        simpa only [V,ite_eq_right hn,Set.mem_compl_iff] using hou
      exact hnot (subset_closure (hy_i i))
    let el : Good := ⟨label,hGood⟩
    refine Set.mem_iUnion.2 ⟨E.symm el,hy,?_⟩
    intro i _
    simpa only [E.apply_symm_apply] using hy_i i
  · intro σ i
    exact offTipScalarCell_closure_value (dist i) a (y₀ i) ha ((E σ).1 i) ((E σ).2 i)
  · intro σ y hy i
    exact offTipScalarCell_value (dist i) a (y i) ha ((E σ).1 i) (hy.2 i (Set.mem_univ _))

/-- Strictly away from the actual crease values, the free t coordinate is
governed by a single affine branch on an open two-sided interval. -/
theorem offTip_freeCoordinate_affine {a t₀ : ℝ} (dist : Bool) (ha : 0 < a)
    (h0 : t₀ ≠ 0) (ha' : dist → t₀ ≠ a ∧ t₀ ≠ -a) :
    ∃ l r slope shift : ℝ, t₀ ∈ Set.Ioo l r ∧
      ∀ t ∈ Set.Ioo l r, slope * t + shift = creaseOneCoordinate dist a t := by
  classical
  let s := offTipScalarLabel dist a t₀
  have hCell : offTipScalarCell dist a s ∈ 𝓝 t₀ := by
    cases dist
    · by_cases hneg : t₀ < 0
      · simpa [s,offTipScalarLabel,offTipScalarCell,hneg] using isOpen_Iio.mem_nhds hneg
      · have hp : 0 < t₀ := lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm h0)
        have H : Set.Ici (0:ℝ) ∈ 𝓝 t₀ :=
          Filter.mem_of_superset (isOpen_Ioi.mem_nhds hp) (fun _ hx ↦ hx.le)
        simpa [s,offTipScalarLabel,offTipScalarCell,hneg] using H
    · obtain ⟨hpos,hneg⟩ := ha' (by decide)
      by_cases hm : t₀ < -a
      · simpa [s,offTipScalarLabel,offTipScalarCell,hm] using isOpen_Iio.mem_nhds hm
      · by_cases hz : t₀ < 0
        · have hm' : -a < t₀ := lt_of_le_of_ne (le_of_not_gt hm) (Ne.symm hneg)
          have H : Set.Ico (-a) 0 ∈ 𝓝 t₀ :=
            Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hm',hz⟩) Set.Ioo_subset_Ico_self
          simpa [s,offTipScalarLabel,offTipScalarCell,hm,hz] using H
        · by_cases hp : t₀ < a
          · have hz' : 0 < t₀ := lt_of_le_of_ne (le_of_not_gt hz) (Ne.symm h0)
            have H : Set.Ico 0 a ∈ 𝓝 t₀ :=
              Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hz',hp⟩) Set.Ioo_subset_Ico_self
            simpa [s,offTipScalarLabel,offTipScalarCell,hm,hz,hp] using H
          · have hp' : a < t₀ := lt_of_le_of_ne (le_of_not_gt hp) (Ne.symm hpos)
            have H : Set.Ici a ∈ 𝓝 t₀ :=
              Filter.mem_of_superset (isOpen_Ioi.mem_nhds hp') (fun _ hx ↦ hx.le)
            simpa [s,offTipScalarLabel,offTipScalarCell,hm,hz,hp] using H
  obtain ⟨l,r,h₀,hlr⟩ := mem_nhds_iff_exists_Ioo_subset.mp hCell
  exact ⟨l,r,offTipScalarSlope dist s,offTipScalarShift dist a s,h₀,
    fun t ht ↦ offTipScalarCell_value dist a t ha s (hlr ht)⟩

end TuranConvex
