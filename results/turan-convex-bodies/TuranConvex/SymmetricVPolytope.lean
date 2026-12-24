module

public import TuranConvex.HausdorffOpenness
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Symmetric V-polytopes and relative approximation in the strict locus -/

public section

open MeasureTheory
open scoped Pointwise

namespace TuranConvex

/-- A genuine finite V-representation with an origin-symmetric generator set. -/
def IsSymmetricVPolytope {d : ℕ} (P : SymmetricBody d) : Prop :=
  ∃ A : Finset (Ambient d),
    (∀ x ∈ A, -x ∈ A) ∧
      (P.1 : Set (Ambient d)) = convexHull ℝ (A : Set (Ambient d))

/-- The manuscript's actual strict Turán failure locus in body Hausdorff space. -/
def turanStrictLocus (d : ℕ) : Set (SymmetricBody d) :=
  {K | (volume (K.1 : Set (Ambient d))).toReal <
    turanConstant ((2 : ℝ) • (K.1 : Set (Ambient d)))}

/-- Approximate any actual body from inside by a symmetric finite V-polytope. -/
theorem exists_inner_symmetricVPolytope {d : ℕ}
    (L : SymmetricBody d) {r : ℝ} (hr : 0 < r) :
    ∃ P : SymmetricBody d, IsSymmetricVPolytope P ∧
      (P.1 : Set (Ambient d)) ⊆ (L.1 : Set (Ambient d)) ∧
      dist P L < r := by
  classical
  let S := (L.1 : Set (Ambient d))
  have hS : Convex ℝ S := L.1.convex
  have hrad : 0 < r / 2 := half_pos hr
  obtain ⟨T,hTS,hT,hcover⟩ := L.1.isCompact.finite_cover_balls hrad
  have hSpan : affineSpan ℝ S = ⊤ :=
    (hS.interior_nonempty_iff_affineSpan_eq_top).mp L.2.2
  obtain ⟨U,hUS,b,hb⟩ := AffineBasis.exists_affine_subbasis hSpan
  have hUspan : affineSpan ℝ U = ⊤ := by
    simpa only [hb, Subtype.range_coe] using b.tot
  let B := T ∪ U
  let F := B ∪ (fun x : Ambient d ↦ -x) '' B
  have hB : B.Finite := hT.union b.setFinite
  have hF : F.Finite := hB.union (hB.image _)
  have hBS : B ⊆ S := Set.union_subset hTS hUS
  have hFS : F ⊆ S := by
    refine Set.union_subset hBS ?_
    rintro _ ⟨y,hy,rfl⟩
    exact L.2.1 y (hBS hy)
  have hUF : U ⊆ F := fun _ hx ↦
    Set.mem_union_left _ (Set.mem_union_right _ hx)
  have hTF : T ⊆ F := fun _ hx ↦
    Set.mem_union_left _ (Set.mem_union_left _ hx)
  have hFneg : ∀ x ∈ F, -x ∈ F := by
    intro x hx
    rcases hx with hx | ⟨y,hy,rfl⟩
    · exact Set.mem_union_right _ ⟨x,hx,rfl⟩
    · exact Set.mem_union_left _ (by simpa only [neg_neg] using hy)
  have hNegF : -F = F := by
    ext x
    rw [Set.mem_neg]
    exact ⟨fun hx ↦ by simpa only [neg_neg] using hFneg (-x) hx, hFneg x⟩
  let C := convexHull ℝ F
  have hCc : Convex ℝ C := convex_convexHull ℝ F
  have hCk : IsCompact C := hF.isCompact_convexHull ℝ
  have hCi : (interior C).Nonempty := by
    apply (interior_convexHull_nonempty_iff_affineSpan_eq_top).2
    apply top_unique
    rw [← hUspan]
    exact affineSpan_mono ℝ hUF
  have hCs : ∀ x ∈ C, -x ∈ C := by
    intro x hx
    have hNegC : -C = C := by
      change -convexHull ℝ F = convexHull ℝ F
      rw [← convexHull_neg, hNegF]
    rw [← hNegC]
    exact Set.neg_mem_neg.mpr hx
  have hCS : C ⊆ S := convexHull_min hFS hS
  let P : SymmetricBody d :=
    ⟨⟨C,hCc,hCk,hCi.mono interior_subset⟩,hCs,hCi⟩
  have hpoly : IsSymmetricVPolytope P := by
    refine ⟨hF.toFinset, ?_, ?_⟩
    · intro x hx
      exact hF.mem_toFinset.mpr (hFneg x (hF.mem_toFinset.mp hx))
    · change C = convexHull ℝ (hF.toFinset : Set (Ambient d))
      rw [hF.coe_toFinset]
  have hdist : Metric.hausdorffDist C S ≤ r / 2 := by
    apply Metric.hausdorffDist_le_of_mem_dist hrad.le
    · intro x hx
      exact ⟨x, hCS hx, by simpa only [dist_self] using hrad.le⟩
    · intro x hx
      obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hcover hx)
      exact ⟨y, subset_convexHull ℝ F (hTF hy), (Metric.mem_ball.mp hxy).le⟩
  change dist P L ≤ r / 2 at hdist
  exact ⟨P,hpoly,hCS,hdist.trans_lt (half_lt_self hr)⟩

/-- Relative density only: every strict body is a limit of strict symmetric
V-polytopes. This is not density of either strict class in the ambient space. -/
theorem symmetricVPolytopes_dense_in_turanStrictLocus (d : ℕ) :
    turanStrictLocus d ⊆
      closure (turanStrictLocus d ∩ {P | IsSymmetricVPolytope P}) := by
  have hOpen : IsOpen (turanStrictLocus d) := isOpen_turan_strict_locus d
  intro L hL
  rw [Metric.mem_closure_iff]
  intro r hr
  obtain ⟨ρ,hρ,hball⟩ := Metric.isOpen_iff.mp hOpen L hL
  obtain ⟨P,hpoly,_,hPL⟩ :=
    exists_inner_symmetricVPolytope L (lt_min hr hρ)
  have hP : P ∈ turanStrictLocus d :=
    hball (Metric.mem_ball.mpr (hPL.trans_le (min_le_right r ρ)))
  exact ⟨P,⟨hP,hpoly⟩,by rw [dist_comm]; exact hPL.trans_le (min_le_left r ρ)⟩

end TuranConvex
