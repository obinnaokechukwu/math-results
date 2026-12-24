module

public import TuranConvex.CreasedSections
import all TuranConvex.CreasedSections
import all TuranConvex.StripPolynomialApproximation
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Section 5: pinned-slice geometry, before local graphs or Fourier asymptotics -/

public section

open Filter

open scoped BigOperators Pointwise RealInnerProductSpace Topology

namespace TuranConvex

/-- The actual affine slice given by pinning coordinates of the frame. -/
def creasePinnedSlice {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Ambient d))
    (P : Finset (Fin d)) (c : Fin d → ℝ) : Set (Ambient d) :=
  {w | ∀ j ∈ P, creaseCoordinate b j w = c j}

/-- The exact creases in the horizontal variables: a distinguished coordinate
has three, every other horizontal coordinate has one. -/
def creaseCoordinateActive {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Ambient d))
    (h : Fin d) (a : ℝ) (j : Fin d) (w : Ambient d) : Prop :=
  creaseCoordinate b j w = 0 ∨
    (j = h ∧ (creaseCoordinate b j w = a ∨ creaseCoordinate b j w = -a))

/-- A single literal horizontal contribution before multiplication by κ. -/
noncomputable def creaseOneCoordinate (distinguished : Bool) (a x : ℝ) : ℝ :=
  |x| + if distinguished then max (|x| - a) 0 else 0


private theorem creaseB2_affine_line_deriv (x c d : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c*y+d) c x :=
  (hasDerivAt_const_mul (x := x) c).add_const d

private theorem creaseB2_within_deriv_near {f : ℝ → ℝ} {x c d r : ℝ} {S : Set ℝ}
    (hx : x ∈ S) (hr : 0 < r)
    (hEq : ∀ y ∈ S, |y-x| < r → f y = c*y+d) :
    HasDerivWithinAt f c S x := by
  apply (creaseB2_affine_line_deriv x c d).hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ hx
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ y in 𝓝[S] x, y ∈ S),
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr)] with y hy hdist
  exact hEq y hy (by simpa only [Metric.mem_ball,Real.dist_eq] using hdist)

private theorem creaseB2_zero_branch (a x : ℝ) (h : |x| ≤ a) (f : Bool) :
    creaseOneCoordinate f a x = |x| := by
  cases f <;> simp [creaseOneCoordinate,max_eq_right (sub_nonpos.mpr h)]

private theorem creaseB2_outer_plus (a x : ℝ) (ha : 0 ≤ a) (hx : a ≤ x) :
    creaseOneCoordinate true a x = 2*x-a := by
  change |x|+max (|x|-a) 0 = _
  rw [abs_of_nonneg (ha.trans hx),max_eq_left (sub_nonneg.mpr hx)]
  ring

private theorem creaseB2_outer_minus (a x : ℝ) (ha : 0 ≤ a) (hx : x ≤ -a) :
    creaseOneCoordinate true a x = (-2)*x-a := by
  have hx0 : x ≤ 0 := hx.trans (neg_nonpos.mpr ha)
  change |x|+max (|x|-a) 0 = _
  rw [abs_of_nonpos hx0,max_eq_left (show 0 ≤ -x-a by linarith)]
  ring

private theorem creaseB2_coord_section {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) {v h : Fin d} (hv : h ≠ v)
    (a : ℝ) (i : Fin 3) (z : ℝ) (j : Fin d) :
    creaseCoordinate b j (creaseSectionPoint b v h a i z) =
      if j = h then creaseTipOffset a i else if j = v then z else 0 := by
  unfold creaseSectionPoint creaseCoordinate
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  by_cases hj : j = h
  · subst j
    rw [b.orthonormal.inner_eq_zero hv,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one]
    simp
  · rw [b.orthonormal.inner_eq_zero hj,ite_eq_right hj]
    by_cases hjv : j = v
    · subst j
      rw [real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one]
      simp
    · rw [b.orthonormal.inner_eq_zero hjv,ite_eq_right hjv]
      ring

private theorem creaseB2_coord_sub {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (j : Fin d) (w p : Ambient d) :
    creaseCoordinate b j (w-p) = creaseCoordinate b j w-creaseCoordinate b j p := by
  unfold creaseCoordinate
  rw [inner_sub_right]

private theorem creaseB2_coord_ext {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) {w p : Ambient d}
    (he : ∀ j, creaseCoordinate b j w = creaseCoordinate b j p) : w = p := by
  calc
    w = ∑ j, creaseCoordinate b j w • b j := (b.sum_repr' w).symm
    _ = ∑ j, creaseCoordinate b j p • b j := by simp_rw [he]
    _ = p := b.sum_repr' p

private theorem creaseB2_fderiv_coord_sum {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d))
    (D : Ambient d →L[ℝ] ℝ) (q : Ambient d) :
    D q = ∑ j, D (b j)*creaseCoordinate b j q := by
  conv_lhs => rw [← b.sum_repr' q]
  simp only [map_sum,map_smul,smul_eq_mul,creaseCoordinate,mul_comm]

private theorem creaseB2_line_convex {d : ℕ} {f : Ambient d → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (p q : Ambient d) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ f (p+t • q)) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy a c ha hc hac
  change f (p+(a*x+c*y) • q) ≤ a • f (p+x • q)+c • f (p+y • q)
  have ht : p+(a*x+c*y) • q = a • (p+x • q)+c • (p+y • q) := by
    calc
      _ = (a+c) • p+(a*x+c*y) • q := by rw [hac,one_smul]
      _ = _ := by module
  rw [ht]
  exact hf.2 (Set.mem_univ (p+x • q)) (Set.mem_univ (p+y • q)) ha hc hac

private theorem creaseB2_line_deriv {d : ℕ} {f : Ambient d → ℝ}
    {p : Ambient d} (hp : DifferentiableAt ℝ f p) (q : Ambient d) :
    HasDerivAt (fun t : ℝ ↦ f (p+t • q)) ((fderiv ℝ f p) q) 0 := by
  have hlin : HasDerivAt (fun s : ℝ ↦ p+s • q) q 0 := by
    simpa only [Pi.add_def,zero_add,one_smul] using
      (hasDerivAt_const (0:ℝ) p).add ((hasDerivAt_id' (0:ℝ)).smul_const q)
  exact HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hp.hasFDerivAt hlin (by simp)

private theorem creaseB2_tangent {d : ℕ} {f : Ambient d → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {p w : Ambient d} {c : ℝ}
    (hD : HasDerivAt (fun t : ℝ ↦ f (p+t • (w-p))) c 0) : c ≤ f w-f p := by
  have hh := (creaseB2_line_convex hf p (w-p)).le_slope_of_hasDerivAt
    (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ)) zero_lt_one hD
  rwa [slope_def_field,sub_zero,div_one,one_smul,zero_smul,add_zero,add_sub_cancel] at hh

private theorem creaseB2_fin_pinned_subset {d : ℕ} (v : Fin d) (P : Finset (Fin d))
    (hv : v ∉ P) : P ⊆ Finset.univ.erase v := by
  intro j hj
  exact Finset.mem_erase.mpr ⟨fun he ↦ hv (he ▸ hj),Finset.mem_univ j⟩

private theorem creaseB2_coord_split {d : ℕ} (v : Fin d) (P : Finset (Fin d))
    (hv : v ∉ P) (f : Fin d → ℝ) :
    (∑ j, f j) = f v+(∑ j ∈ P, f j)+∑ j ∈ (Finset.univ.erase v) \ P, f j := by
  rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ v)]
  rw [← Finset.sum_sdiff (creaseB2_fin_pinned_subset v P hv)]
  ring

private theorem creaseB2_pinned_base {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) {v h : Fin d} (hv : h ≠ v)
    (a : ℝ) (P : Finset (Fin d)) (c : Fin d → ℝ) (hP : v ∉ P)
    (hc : ∀ j ∈ P, c j = 0 ∨ (j = h ∧ (c j = a ∨ c j = -a))) :
    ∃ i : Fin 3, (∀ z, creaseSectionPoint b v h a i z ∈ creasePinnedSlice b P c) ∧
      (∀ z j, j ∈ (Finset.univ.erase v) \ P →
        creaseCoordinate b j (creaseSectionPoint b v h a i z) = 0) := by
  have hidx : ∃ i : Fin 3, (h ∈ P → creaseTipOffset a i = c h) ∧
      (h ∉ P → creaseTipOffset a i = 0) := by
    by_cases hm : h ∈ P
    · rcases hc h hm with h0|⟨_, hp|hn⟩
      · exact ⟨0,fun _ ↦ by simp [creaseTipOffset,h0],fun hx ↦ (hx hm).elim⟩
      · exact ⟨1,fun _ ↦ by simp [creaseTipOffset,hp],fun hx ↦ (hx hm).elim⟩
      · exact ⟨2,fun _ ↦ by simp [creaseTipOffset,hn],fun hx ↦ (hx hm).elim⟩
    · exact ⟨0,fun he ↦ (hm he).elim,fun _ ↦ by simp [creaseTipOffset]⟩
  obtain ⟨i,hi,hif⟩ := hidx
  refine ⟨i,?_,?_⟩
  · intro z j hj
    have hjv : j ≠ v := fun he ↦ hP (he ▸ hj)
    rw [creaseB2_coord_section b hv]
    by_cases hjh : j = h
    · subst j
      simpa using hi hj
    · rw [ite_eq_right hjh,ite_eq_right hjv]
      rcases hc j hj with he|⟨he,_⟩
      · exact he.symm
      · exact (hjh he).elim
  · intro z j hj
    have hmem := Finset.mem_sdiff.mp hj
    have hjv := (Finset.mem_erase.mp hmem.1).1
    rw [creaseB2_coord_section b hv]
    by_cases hjh : j = h
    · subst j
      simpa using hif hmem.2
    · rw [ite_eq_right hjh,ite_eq_right hjv]

private theorem creaseB2_pinned_tangent {d : ℕ} {Φ : Ambient d → ℝ}
    (hConv : ConvexOn ℝ Set.univ Φ) (hDiff : Differentiable ℝ Φ)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (hv : h ≠ v)
    {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a)
    (P : Finset (Fin d)) (c : Fin d → ℝ) (hP : v ∉ P) {p w : Ambient d}
    (hp : p ∈ creasePinnedSlice b P c) (hw : w ∈ creasePinnedSlice b P c)
    (hp0 : ∀ j ∈ (Finset.univ.erase v) \ P, creaseCoordinate b j p = 0)
    (hJp : creaseLevel Φ b v h κ a p = 1)
    (hD : ∀ j, j ≠ v → |(fderiv ℝ Φ p) (b j)| < κ/2) :
    (fderiv ℝ Φ p) (b v) * (creaseCoordinate b v w - creaseCoordinate b v p) +
      (κ/2)*(∑ j ∈ (Finset.univ.erase v) \ P, |creaseCoordinate b j w|) ≤
        creaseLevel Φ b v h κ a w - 1 := by
  let H := Finset.univ.erase v
  let free := H \ P
  let D := fderiv ℝ Φ p
  let X := creaseCoordinate b
  have hDP := creaseB2_tangent hConv (creaseB2_line_deriv (hDiff p) (w-p))
  have hDec : D (w-p) = D (b v)*(X v w-X v p) +
      ∑ j ∈ free, D (b j)*X j w := by
    rw [creaseB2_fderiv_coord_sum b]
    rw [creaseB2_coord_split v P hP]
    have hpin : (∑ j ∈ P, D (b j)*X j (w-p)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      change D (b j)*creaseCoordinate b j (w-p) = 0
      rw [creaseB2_coord_sub,hw j hj,hp j hj,sub_self,mul_zero]
    rw [hpin,add_zero]
    congr 1
    · rw [creaseB2_coord_sub]
    · apply Finset.sum_congr rfl
      intro j hj
      change D (b j)*creaseCoordinate b j (w-p) = _
      rw [creaseB2_coord_sub,hp0 j hj,sub_zero]
  have hLower (j : Fin d) (hj : j ∈ free) : -(κ/2) * |X j w| ≤ D (b j)*X j w := by
    have hjv := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hj).1).1
    calc
      _ ≤ -( |D (b j)| * |X j w|) := by
        have hh := mul_le_mul_of_nonneg_right (hD j hjv).le (abs_nonneg (X j w))
        linarith
      _ = -|D (b j)*X j w| := by rw [abs_mul]
      _ ≤ _ := neg_abs_le _
  have hsum : -(κ/2)*(∑ j ∈ free, |X j w|) ≤ ∑ j ∈ free, D (b j)*X j w := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hLower
  have hΦ : D (b v)*(X v w-X v p) - (κ/2)*(∑ j ∈ free, |X j w|) ≤ Φ w - Φ p := by
    change D (w-p) ≤ Φ w-Φ p at hDP
    rw [hDec] at hDP
    linarith
  have hs : (∑ j ∈ H, |X j w|) - (∑ j ∈ H, |X j p|) = ∑ j ∈ free, |X j w| := by
    rw [← Finset.sum_sub_distrib]
    have hpart : (∑ j ∈ P, (|X j w| - |X j p|)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      change |creaseCoordinate b j w| - |creaseCoordinate b j p| = 0
      rw [hw j hj,hp j hj,sub_self]
    have hsf := Finset.sum_sdiff (creaseB2_fin_pinned_subset v P hP)
      (f := fun j ↦ |X j w|-|X j p|)
    change (∑ j ∈ free, (|X j w|-|X j p|)) + (∑ j ∈ P, (|X j w|-|X j p|)) =
      (∑ j ∈ H, (|X j w|-|X j p|)) at hsf
    rw [← hsf,hpart,add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    change |X j w|-|creaseCoordinate b j p| = |X j w|
    rw [hp0 j hj,abs_zero,sub_zero]
  have hh : max (|X h p|-a) 0 ≤ max (|X h w|-a) 0 := by
    by_cases hm : h ∈ P
    · change max (|creaseCoordinate b h p|-a) 0 ≤ max (|creaseCoordinate b h w|-a) 0
      rw [hp h hm,hw h hm]
    · have hn : h ∈ free := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hv,Finset.mem_univ _⟩,hm⟩
      change max (|creaseCoordinate b h p|-a) 0 ≤ _
      rw [hp0 h hn,abs_zero,zero_sub,max_eq_right (neg_nonpos.mpr ha.le)]
      exact le_max_right _ _
  rw [← hJp]
  change D (b v)*(X v w-X v p)+(κ/2)*(∑ j ∈ free, |X j w|) ≤
    (Φ w + κ*((∑ j ∈ H, |X j w|)+max (|X h w|-a) 0)) -
    (Φ p + κ*((∑ j ∈ H, |X j p|)+max (|X h p|-a) 0))
  have hhh := mul_le_mul_of_nonneg_left hh hκ.le
  have hhs := congrArg (fun z : ℝ ↦ κ*z) hs
  nlinarith only [hΦ,hhh,hhs]

private theorem creaseB2_pinned_slack {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v : Fin d) (P : Finset (Fin d)) (c : Fin d → ℝ)
    {p w : Ambient d} (hp : p ∈ creasePinnedSlice b P c) (hw : w ∈ creasePinnedSlice b P c)
    (hp0 : ∀ j ∈ (Finset.univ.erase v) \ P, creaseCoordinate b j p = 0)
    {κ A : ℝ} (hκ : 0 < κ)
    (hineq : A*(creaseCoordinate b v w-creaseCoordinate b v p)+
      (κ/2)*(∑ j ∈ (Finset.univ.erase v) \ P, |creaseCoordinate b j w|) ≤ 0) :
    A*(creaseCoordinate b v w-creaseCoordinate b v p) ≤ 0 ∧
      (creaseCoordinate b v w = creaseCoordinate b v p → w = p) := by
  let free := (Finset.univ.erase v) \ P
  let s := ∑ j ∈ free, |creaseCoordinate b j w|
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨?_,?_⟩
  · have hnonneg : 0 ≤ (κ/2)*s := mul_nonneg (by positivity) hs
    change _+(κ/2)*s ≤ 0 at hineq
    linarith
  · intro hZ
    change A*(creaseCoordinate b v w-creaseCoordinate b v p)+(κ/2)*s ≤ 0 at hineq
    rw [hZ,sub_self,mul_zero,zero_add] at hineq
    have hs0 : s = 0 := by
      refine le_antisymm ?_ hs
      by_contra! h
      exact (not_lt_of_ge hineq) (mul_pos (by positivity : 0 < κ/2) h)
    apply creaseB2_coord_ext b
    intro j
    by_cases hj : j = v
    · subst j
      exact hZ
    by_cases hjP : j ∈ P
    · rw [hw j hjP,hp j hjP]
    · have hjF : j ∈ free := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩,hjP⟩
      have hz : |creaseCoordinate b j w| ≤ s :=
        Finset.single_le_sum (fun k _ ↦ abs_nonneg (creaseCoordinate b k w)) hjF
      rw [hs0] at hz
      have hz' : creaseCoordinate b j w = 0 := abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))
      rw [hz',hp0 j hjF]

/-- The actual two endpoint support inequalities in an arbitrary permitted
pinned slice. They yield unique vertical extrema of that slice, not of K
as a whole. The free coordinates vanish at the two base tips. -/
theorem creased_pinned_slice_support {d M : ℕ}
    (ell : Fin M → Ambient d →L[ℝ] ℝ) (k : ℕ) (hk : 0 < k) (ε : ℝ) (hε : 0 < ε)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (κ a : ℝ)
    (K : SymmetricBody d) (zLower zUpper : Fin 3 → ℝ)
    (hs : CreasedSixTipSections (symmetricStripPolynomial ell k ε) b v h κ a K zLower zUpper)
    (P : Finset (Fin d)) (c : Fin d → ℝ) (hv : v ∉ P)
    (hc : ∀ j ∈ P, c j = 0 ∨ (j = h ∧ (c j = a ∨ c j = -a))) :
    let Φ := symmetricStripPolynomial ell k ε
    let J := creaseLevel Φ b v h κ a
    let T := creasePinnedSlice b P c
    let free := (Finset.univ.erase v) \ P
    ∃ i : Fin 3,
      let pLower := creaseSectionPoint b v h a i (zLower i)
      let pUpper := creaseSectionPoint b v h a i (zUpper i)
      pLower ∈ T ∧ pUpper ∈ T ∧
      (∀ j ∈ free, creaseCoordinate b j pLower = 0 ∧ creaseCoordinate b j pUpper = 0) ∧
      (∀ w ∈ T,
        (fderiv ℝ Φ pLower) (b v) * (creaseCoordinate b v w - creaseCoordinate b v pLower) +
          (κ / 2) * (∑ j ∈ free, |creaseCoordinate b j w|) ≤ J w - 1 ∧
        (fderiv ℝ Φ pUpper) (b v) * (creaseCoordinate b v w - creaseCoordinate b v pUpper) +
          (κ / 2) * (∑ j ∈ free, |creaseCoordinate b j w|) ≤ J w - 1) ∧
      (∀ w ∈ (K.1 : Set (Ambient d)) ∩ T,
        creaseCoordinate b v pLower ≤ creaseCoordinate b v w ∧
        creaseCoordinate b v w ≤ creaseCoordinate b v pUpper ∧
        (creaseCoordinate b v w = creaseCoordinate b v pLower → w = pLower) ∧
        (creaseCoordinate b v w = creaseCoordinate b v pUpper → w = pUpper)) := by
  let Φ := symmetricStripPolynomial ell k ε
  let J := creaseLevel Φ b v h κ a
  let T := creasePinnedSlice b P c
  let free := (Finset.univ.erase v) \ P
  obtain ⟨i,hpin,hfree⟩ := creaseB2_pinned_base b hs.horizontal_ne a P c hv hc
  let pLower := creaseSectionPoint b v h a i (zLower i)
  let pUpper := creaseSectionPoint b v h a i (zUpper i)
  have hLower : J pLower = 1 := (hs.section_level i _).mpr (Or.inl rfl)
  have hUpper : J pUpper = 1 := (hs.section_level i _).mpr (Or.inr rfl)
  obtain ⟨hΦ,hConv,_,_,_⟩ := symmetricStripPolynomial_properties ell k hk ε hε
  have hConv' : ConvexOn ℝ Set.univ Φ := (strongConvexOn_zero.mp (hConv.mono (by positivity)))
  have hDiff : Differentiable ℝ Φ := hΦ.differentiable (by simp)
  have hL (w) (hw : w ∈ T) :
      (fderiv ℝ Φ pLower) (b v)*(creaseCoordinate b v w-creaseCoordinate b v pLower) +
        (κ/2)*(∑ j ∈ free, |creaseCoordinate b j w|) ≤ J w-1 :=
    creaseB2_pinned_tangent hConv' hDiff b v h hs.horizontal_ne hs.strength_pos hs.offset_pos P c hv
      (hpin _) hw (hfree _) hLower (fun j hj ↦ (hs.horizontal_small i j hj).1)
  have hU (w) (hw : w ∈ T) :
      (fderiv ℝ Φ pUpper) (b v)*(creaseCoordinate b v w-creaseCoordinate b v pUpper) +
        (κ/2)*(∑ j ∈ free, |creaseCoordinate b j w|) ≤ J w-1 :=
    creaseB2_pinned_tangent hConv' hDiff b v h hs.horizontal_ne hs.strength_pos hs.offset_pos P c hv
      (hpin _) hw (hfree _) hUpper (fun j hj ↦ (hs.horizontal_small i j hj).2)
  refine ⟨i,hpin _,hpin _,fun j hj ↦ ⟨hfree _ j hj,hfree _ j hj⟩,
    fun w hw ↦ ⟨hL w hw,hU w hw⟩,?_⟩
  intro w hw
  have hwJ : J w ≤ 1 := by
    have h := hw.1
    rw [hs.carrier_eq] at h
    exact h
  have hz : J w-1 ≤ 0 := sub_nonpos.mpr hwJ
  obtain ⟨hLow,heLow⟩ :=
    creaseB2_pinned_slack b v P c (hpin (zLower i)) hw.2 (hfree (zLower i))
      hs.strength_pos ((hL w hw.2).trans hz)
  obtain ⟨hUp,heUp⟩ :=
    creaseB2_pinned_slack b v P c (hpin (zUpper i)) hw.2 (hfree (zUpper i))
      hs.strength_pos ((hU w hw.2).trans hz)
  have hl := hs.lower_vertical i
  have hu := hs.upper_vertical i
  refine ⟨?_,?_,heLow,heUp⟩
  · by_contra! hh
    exact (not_lt_of_ge hLow) (mul_pos_of_neg_of_neg hl (sub_neg.mpr hh))
  · by_contra! hh
    exact (not_lt_of_ge hUp) (mul_pos hu (sub_pos.mpr hh))

private theorem creaseB2_coord_line {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (j : Fin d) (w q : Ambient d) (t : ℝ) :
    creaseCoordinate b j (w+t • q) = creaseCoordinate b j w+t*creaseCoordinate b j q := by
  unfold creaseCoordinate
  rw [inner_add_right,real_inner_smul_right]

private theorem creaseB2_coord_basis {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (i j : Fin d) :
    creaseCoordinate b i (b j) = if i = j then 1 else 0 := by
  unfold creaseCoordinate
  by_cases he : i = j
  · subst i
    rw [real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one]
    simp
  · rw [b.orthonormal.inner_eq_zero he,ite_eq_right he]

private theorem creaseB2_level_sum {d : ℕ} (Φ : Ambient d → ℝ)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) {v h : Fin d} (hv : h ≠ v)
    (κ a : ℝ) (w : Ambient d) :
    creaseLevel Φ b v h κ a w =
      Φ w + κ*(∑ j ∈ Finset.univ.erase v, creaseOneCoordinate (decide (j = h)) a (creaseCoordinate b j w)) := by
  have hsum : (∑ j ∈ Finset.univ.erase v, if decide (j = h) then
      max (|creaseCoordinate b j w|-a) 0 else 0) = max (|creaseCoordinate b h w|-a) 0 := by
    rw [Finset.sum_eq_single h]
    · simp
    · intro j hj hne
      simp [hne]
    · intro hh
      exact (hh (Finset.mem_erase.mpr ⟨hv,Finset.mem_univ h⟩)).elim
  unfold creaseLevel creaseOneCoordinate
  rw [Finset.sum_add_distrib,hsum]

private theorem creaseB2_scalar_differentiable (a x : ℝ) (ha : 0 < a) (f : Bool)
    (hx : x ≠ 0) (hs : f = true → x ≠ a ∧ x ≠ -a) :
    DifferentiableAt ℝ (creaseOneCoordinate f a) x := by
  have _sourceOffset : 0 < a := ha
  have hAbsD : DifferentiableAt ℝ (fun y : ℝ ↦ |y|) x := by
    rcases lt_or_gt_of_ne hx with hNeg|hPos
    · apply HasDerivAt.differentiableAt ((hasDerivAt_neg (x := x)).congr_of_eventuallyEq ?_)
      filter_upwards [gt_mem_nhds hNeg] with y hy
      exact abs_of_neg hy
    · apply HasDerivAt.differentiableAt ((hasDerivAt_id' x).congr_of_eventuallyEq ?_)
      filter_upwards [lt_mem_nhds hPos] with y hy
      exact abs_of_pos hy
  have hAbs := hAbsD.hasDerivAt
  cases f
  · have he : creaseOneCoordinate false a = (fun y : ℝ ↦ |y|) := by
      funext y
      change |y|+0 = |y|
      exact add_zero _
    rw [he]
    exact hAbsD
  · have hneq := hs rfl
    have hAne : |x| ≠ a := by
      intro he
      by_cases hn : 0 ≤ x
      · exact hneq.1 (by rwa [abs_of_nonneg hn] at he)
      · rw [abs_of_nonpos (le_of_not_ge hn)] at he
        exact hneq.2 (by linarith)
    rcases lt_or_gt_of_ne hAne with hlt|hgt
    · have hev : ∀ᶠ u in 𝓝 x, |u| < a := continuous_abs.continuousAt.eventually (gt_mem_nhds hlt)
      apply HasDerivAt.differentiableAt (hAbs.congr_of_eventuallyEq ?_)
      filter_upwards [hev] with u hu
      exact creaseB2_zero_branch a u hu.le true
    · have hev : ∀ᶠ u in 𝓝 x, a < |u| := continuous_abs.continuousAt.eventually (lt_mem_nhds hgt)
      apply HasDerivAt.differentiableAt ((hAbs.add (hAbs.sub_const a)).congr_of_eventuallyEq ?_)
      filter_upwards [hev] with u hu
      change |u| + max (|u|-a) 0 = |u| + (|u|-a)
      rw [max_eq_left (sub_nonneg.mpr hu.le)]

private theorem creaseB2_level_convex {d : ℕ} {Φ : Ambient d → ℝ}
    (hΦ : ConvexOn ℝ Set.univ Φ) (b : OrthonormalBasis (Fin d) ℝ (Ambient d))
    (v h : Fin d) {κ : ℝ} (hκ : 0 ≤ κ) (a : ℝ) :
    ConvexOn ℝ Set.univ (creaseLevel Φ b v h κ a) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy s t hs ht hst
  have hcoord (j) :
      creaseCoordinate b j (s • x+t • y) = s*creaseCoordinate b j x+t*creaseCoordinate b j y :=
    by unfold creaseCoordinate; rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have hAb (j) : |creaseCoordinate b j (s • x+t • y)| ≤
      s*|creaseCoordinate b j x|+t*|creaseCoordinate b j y| := by
    rw [hcoord]
    simpa only [abs_mul,abs_of_nonneg hs,abs_of_nonneg ht] using
      abs_add_le (s*creaseCoordinate b j x) (t*creaseCoordinate b j y)
  have hSum : (∑ j ∈ Finset.univ.erase v, |creaseCoordinate b j (s • x+t • y)|) ≤
      s*(∑ j ∈ Finset.univ.erase v, |creaseCoordinate b j x|) +
      t*(∑ j ∈ Finset.univ.erase v, |creaseCoordinate b j y|) := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _ ↦ hAb j)
  have hMax : max (|creaseCoordinate b h (s • x+t • y)|-a) 0 ≤
      s*max (|creaseCoordinate b h x|-a) 0 + t*max (|creaseCoordinate b h y|-a) 0 := by
    apply max_le
    · have hx' := mul_le_mul_of_nonneg_left (le_max_left (|creaseCoordinate b h x|-a) 0) hs
      have hy' := mul_le_mul_of_nonneg_left (le_max_left (|creaseCoordinate b h y|-a) 0) ht
      nlinarith [hAb h,congrArg (fun w : ℝ ↦ w*a) hst]
    · exact add_nonneg (mul_nonneg hs (le_max_right _ _)) (mul_nonneg ht (le_max_right _ _))
  have hf := hΦ.2 hx hy hs ht hst
  simp only [creaseLevel,smul_eq_mul] at hf ⊢
  have h1 := mul_le_mul_of_nonneg_left hSum hκ
  have h2 := mul_le_mul_of_nonneg_left hMax hκ
  nlinarith only [hf,h1,h2]

private theorem creaseB2_restricted_line_formula {d : ℕ} {Φ : Ambient d → ℝ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) {v h : Fin d} (hv : h ≠ v)
    (κ a : ℝ) (ha : 0 < a) (w : Ambient d) (hΦ : DifferentiableAt ℝ Φ w) :
    ∃ (G : Fin d → ℝ), ∀ q : Ambient d,
      (∀ j ∈ Finset.univ.erase v, creaseCoordinateActive b h a j w → creaseCoordinate b j q = 0) →
      HasDerivAt (fun t : ℝ ↦ creaseLevel Φ b v h κ a (w+t • q))
        (∑ j, G j*creaseCoordinate b j q) 0 := by
  classical
  let H := Finset.univ.erase v
  let X := creaseCoordinate b
  let F (j : Fin d) := creaseOneCoordinate (decide (j = h)) a
  let C (j : Fin d) := deriv (F j) (X j w)
  let D := fderiv ℝ Φ w
  let G (j : Fin d) := D (b j) + if j = v then 0 else κ*C j
  refine ⟨G,?_⟩
  intro q hq
  have hterm (j : Fin d) (hj : j ∈ H) :
      HasDerivAt (fun t : ℝ ↦ F j (X j (w+t • q))) (C j*X j q) 0 := by
    by_cases hc : creaseCoordinateActive b h a j w
    · have hs : X j q = 0 := hq j hj hc
      have hEq : (fun t : ℝ ↦ F j (X j (w+t • q))) = (fun _ : ℝ ↦ F j (X j w)) := by
        funext t
        change F j (creaseCoordinate b j (w+t • q)) = F j (X j w)
        rw [creaseB2_coord_line]
        change F j (X j w + t*X j q) = F j (X j w)
        rw [hs,mul_zero,add_zero]
      rw [hEq,hs,mul_zero]
      exact hasDerivAt_const _ _
    · have hn : X j w ≠ 0 := fun he ↦ hc (Or.inl he)
      have hDiff : DifferentiableAt ℝ (F j) (X j w) :=
        creaseB2_scalar_differentiable a (X j w) ha _ hn (by
          intro hjh
          have he : j = h := of_decide_eq_true hjh
          exact ⟨fun H ↦ hc (Or.inr ⟨he,Or.inl H⟩),fun H ↦ hc (Or.inr ⟨he,Or.inr H⟩)⟩)
      have hl : HasDerivAt (fun t : ℝ ↦ X j (w+t • q)) (X j q) 0 := by
        simp_rw [show ∀ t : ℝ, X j (w+t • q) = X j w+t*X j q from creaseB2_coord_line b j w q]
        convert creaseB2_affine_line_deriv 0 (X j q) (X j w) using 1
        funext t
        ring
      exact hDiff.hasDerivAt.comp_of_eq (0:ℝ) hl (by simp)
  have hj := (creaseB2_line_deriv hΦ q).add
    ((HasDerivAt.fun_sum (u := H) (fun j hj ↦ hterm j hj)).const_mul κ)
  have hEq : (∑ j, G j*X j q) = D q+κ*(∑ j ∈ H, C j*X j q) := by
    have hC : (∑ j : Fin d, (if j = v then 0 else κ*C j)*X j q) = κ*(∑ j ∈ H, C j*X j q) := by
      have hv0 : (if v = v then 0 else κ * C v) * X v q = 0 := by simp
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ v)]
      rw [hv0,add_zero,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [ite_eq_right (Finset.mem_erase.mp hj).1,mul_assoc]
    simp_rw [G,add_mul]
    rw [Finset.sum_add_distrib,hC,←creaseB2_fderiv_coord_sum b]
  simp_rw [creaseB2_level_sum Φ b hv κ a]
  rw [hEq]
  exact hj

/-- Away from the six actual tips, one non-active horizontal direction has
a nonzero derivative along the genuine line. Ambient differentiability of
the creased function at a crease is neither required nor concluded. -/
theorem creased_boundary_exists_free_partial {d M : ℕ}
    (ell : Fin M → Ambient d →L[ℝ] ℝ) (k : ℕ) (hk : 0 < k) (ε : ℝ) (hε : 0 < ε)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (κ a : ℝ)
    (K : SymmetricBody d) (zLower zUpper : Fin 3 → ℝ)
    (hs : CreasedSixTipSections (symmetricStripPolynomial ell k ε) b v h κ a K zLower zUpper)
    (w : Ambient d) (hw : creaseLevel (symmetricStripPolynomial ell k ε) b v h κ a w = 1)
    (hne : ∀ i, w ≠ creaseSectionPoint b v h a i (zLower i) ∧
      w ≠ creaseSectionPoint b v h a i (zUpper i)) :
    ∃ (j : Fin d) (c : ℝ), j ≠ v ∧ ¬ creaseCoordinateActive b h a j w ∧ c ≠ 0 ∧
      HasDerivAt (fun t : ℝ ↦
        creaseLevel (symmetricStripPolynomial ell k ε) b v h κ a (w + t • b j)) c 0 := by
  classical
  by_contra hnone
  let Φ := symmetricStripPolynomial ell k ε
  let J := creaseLevel Φ b v h κ a
  let X := creaseCoordinate b
  let H := Finset.univ.erase v
  let active (j : Fin d) := creaseCoordinateActive b h a j w
  let P := H.filter active
  let c (j : Fin d) := X j w
  let T := creasePinnedSlice b P c
  have hP : v ∉ P := by simp [P,H]
  have hcp : ∀ j ∈ P, c j = 0 ∨ (j = h ∧ (c j = a ∨ c j = -a)) :=
    fun j hj ↦ (Finset.mem_filter.mp hj).2
  have hwT : w ∈ T := fun _ _ ↦ rfl
  have hwJ : J w = 1 := hw
  have hwK : w ∈ (K.1 : Set (Ambient d)) := by
    rw [hs.carrier_eq]
    exact hwJ.le
  obtain ⟨hΦ,hSC,_,_,_⟩ := symmetricStripPolynomial_properties ell k hk ε hε
  have hConv : ConvexOn ℝ Set.univ Φ := strongConvexOn_zero.mp (hSC.mono (by positivity))
  have hJConv : ConvexOn ℝ Set.univ J := creaseB2_level_convex hConv b v h hs.strength_pos.le a
  obtain ⟨G,hG⟩ := creaseB2_restricted_line_formula b hs.horizontal_ne κ a hs.offset_pos w
    (hΦ.differentiable (by simp) w)
  have hfree (j : Fin d) (hjv : j ≠ v) (hj : ¬active j) : G j = 0 := by
    by_contra hneG
    have hcol : (∑ i, G i*X i (b j)) = G j := by
      rw [Finset.sum_eq_single j]
      · change G j * creaseCoordinate b j (b j) = _
        rw [creaseB2_coord_basis,ite_eq_left rfl,mul_one]
      · intro i _ hne'
        change G i * creaseCoordinate b i (b j) = 0
        rw [creaseB2_coord_basis,ite_eq_right hne',mul_zero]
      · intro h
        exact (h (Finset.mem_univ j)).elim
    have hq : ∀ i ∈ H, active i → X i (b j) = 0 := by
      intro i _ hi
      have hne' : i ≠ j := by
        intro he
        exact hj (he ▸ hi)
      change creaseCoordinate b i (b j) = 0
      rw [creaseB2_coord_basis,ite_eq_right hne']
    have hd := hG (b j) hq
    rw [hcol] at hd
    exact hnone ⟨j,G j,hjv,hj,hneG,hd⟩
  have hTan (u : Ambient d) (hu : u ∈ T) : G v*(X v u-X v w) ≤ J u-J w := by
    have hq : ∀ i ∈ H, active i → X i (u-w) = 0 := by
      intro i hi hi'
      have hm : i ∈ P := Finset.mem_filter.mpr ⟨hi,hi'⟩
      change creaseCoordinate b i (u-w) = 0
      rw [creaseB2_coord_sub,hu i hm]
      change X i w-X i w = 0
      exact sub_self _
    have hf := hG (u-w) hq
    have hsum : (∑ i, G i*X i (u-w)) = G v*(X v u-X v w) := by
      rw [creaseB2_coord_split v P hP]
      have hP0 : (∑ j ∈ P, G j*X j (u-w)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hm := Finset.mem_filter.mp hj
        rw [hq j hm.1 hm.2,mul_zero]
      have hF0 : (∑ j ∈ H \ P, G j*X j (u-w)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        obtain ⟨hjH,hjP⟩ := Finset.mem_sdiff.mp hj
        rw [hfree j (Finset.mem_erase.mp hjH).1 (fun hh ↦ hjP (Finset.mem_filter.mpr ⟨hjH,hh⟩)),
          zero_mul]
      rw [hP0,hF0,add_zero,add_zero]
      change G v*creaseCoordinate b v (u-w) = _
      rw [creaseB2_coord_sub]
    rw [hsum] at hf
    exact creaseB2_tangent hJConv hf
  obtain ⟨i,hpLT,hpUT,hzero,_ ,hext⟩ :=
    creased_pinned_slice_support ell k hk ε hε b v h κ a K zLower zUpper hs P c hP hcp
  let pLower := creaseSectionPoint b v h a i (zLower i)
  let pUpper := creaseSectionPoint b v h a i (zUpper i)
  have hTL : pLower ∈ T := hpLT
  have hTU : pUpper ∈ T := hpUT
  have hJL : J pLower = 1 := (hs.section_level i _).mpr (Or.inl rfl)
  have hJU : J pUpper = 1 := (hs.section_level i _).mpr (Or.inr rfl)
  have hE := hext w ⟨hwK,hwT⟩
  rcases lt_trichotomy (G v) 0 with hNeg|hZero|hPos
  · have H := hTan pLower hTL
    rw [hJL,hwJ,sub_self] at H
    have hue : X v w ≤ X v pLower := by
      by_contra! h
      exact (not_lt_of_ge H) (mul_pos_of_neg_of_neg hNeg (sub_neg.mpr h))
    exact (hne i).1 (hE.2.2.1 (le_antisymm hue hE.1))
  · let z := (zLower i+zUpper i)/2
    let u := creaseSectionPoint b v h a i z
    have hl := hs.lower_negative i
    have hu := hs.upper_positive i
    have hz1 : zLower i < z := by dsimp [z]; linarith
    have hz2 : z < zUpper i := by dsimp [z]; linarith
    have huK : u ∈ (K.1 : Set (Ambient d)) := (hs.section_mem i z).mpr ⟨hz1.le,hz2.le⟩
    have huJ : J u < 1 := by
      have hle := huK
      rw [hs.carrier_eq] at hle
      exact lt_of_le_of_ne hle (fun hh ↦ ((hs.section_level i z).mp hh).elim
        (fun he ↦ hz1.ne he.symm) (fun he ↦ hz2.ne he))
    have huT : u ∈ T := by
      intro j hj
      have hjv : j ≠ v := fun he ↦ hP (he ▸ hj)
      have heq : creaseCoordinate b j u = creaseCoordinate b j pLower := by
        change creaseCoordinate b j (creaseSectionPoint b v h a i z) =
          creaseCoordinate b j (creaseSectionPoint b v h a i (zLower i))
        simp [creaseB2_coord_section b hs.horizontal_ne,hjv]
      exact heq.trans (hTL j hj)
    have H := hTan u huT
    rw [hZero,zero_mul,hwJ] at H
    exact (not_le_of_gt (sub_neg.mpr huJ)) H
  · have H := hTan pUpper hTU
    rw [hJU,hwJ,sub_self] at H
    have hle : X v pUpper ≤ X v w := by
      by_contra! h
      exact (not_lt_of_ge H) (mul_pos hPos (sub_pos.mpr h))
    exact (hne i).2 (hE.2.2.2 (le_antisymm hE.2.1 hle))

/-- These are derivatives of the horizontal crease contribution, not
derivatives of a boundary graph (which requires an additional IFT step). -/
theorem creaseOneCoordinate_one_sided_derivatives (a : ℝ) (ha : 0 < a) :
    (∀ f : Bool,
      HasDerivWithinAt (creaseOneCoordinate f a) (-1) (Set.Iic (0 : ℝ)) 0 ∧
      HasDerivWithinAt (creaseOneCoordinate f a) 1 (Set.Ici (0 : ℝ)) 0) ∧
    (HasDerivWithinAt (creaseOneCoordinate true a) 1 (Set.Iic a) a ∧
      HasDerivWithinAt (creaseOneCoordinate true a) 2 (Set.Ici a) a) ∧
    (HasDerivWithinAt (creaseOneCoordinate true a) (-2) (Set.Iic (-a)) (-a) ∧
      HasDerivWithinAt (creaseOneCoordinate true a) (-1) (Set.Ici (-a)) (-a)) := by
  refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro f
    constructor
    · apply creaseB2_within_deriv_near (d := 0) (r := a) (show (0:ℝ) ∈ Set.Iic 0 from le_rfl) ha
      intro y hy hy'
      rw [sub_zero] at hy'
      rw [creaseB2_zero_branch a y hy'.le f,abs_of_nonpos hy]
      ring
    · apply creaseB2_within_deriv_near (d := 0) (r := a) (show (0:ℝ) ∈ Set.Ici 0 from le_rfl) ha
      intro y hy hy'
      rw [sub_zero] at hy'
      rw [creaseB2_zero_branch a y hy'.le f,abs_of_nonneg hy]
      ring
  · apply creaseB2_within_deriv_near (d := 0) (r := a) (show a ∈ Set.Iic a from le_rfl) ha
    intro y hy hdy
    have hy0 : 0 ≤ y := by linarith [(abs_lt.mp hdy).1]
    have hya : y ≤ a := hy
    rw [creaseB2_zero_branch a y (by rwa [abs_of_nonneg hy0]) true,abs_of_nonneg hy0]
    ring
  · apply (creaseB2_affine_line_deriv a 2 (-a)).hasDerivWithinAt.congr_of_mem
    · intro y hy
      rw [creaseB2_outer_plus a y ha.le hy]
      ring
    · exact le_rfl
  · apply (creaseB2_affine_line_deriv (-a) (-2) (-a)).hasDerivWithinAt.congr_of_mem
    · intro y hy
      rw [creaseB2_outer_minus a y ha.le hy]
      ring
    · exact le_rfl
  · apply creaseB2_within_deriv_near (d := 0) (r := a) (show -a ∈ Set.Ici (-a) from le_rfl) ha
    intro y hy hdy
    have hy0 : y ≤ 0 := by linarith [(abs_lt.mp hdy).2]
    have hya : -a ≤ y := hy
    rw [creaseB2_zero_branch a y (by rw [abs_of_nonpos hy0]; linarith) true,abs_of_nonpos hy0]
    ring

end TuranConvex
