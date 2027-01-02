module
public import Erdos1189.AreaPrefixInterpolation
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

/-- Scatter of selected prime digits is irrelevant to the count: each
prime's prefix has at most e(p)+1 intersections. This theorem converts
the resulting log count at costs p−2 to the actual variational height
at costs p−1, incurring only the sum of one reciprocal per prime. -/
theorem area_prefix_rise_bound (P:Finset ℕ) (e:ℕ→ℕ) (s:ℝ)
    (hP:∀ p∈P,p.Prime∧5≤p) (_hs:0≤s)
    (hcost:(∑ p∈P,(e p:ℝ)*((p:ℝ)-2))≤s) :
    (∑ p∈P,Real.log ((e p:ℝ)+1))≤
      areaHeight s+∑ p∈P,1/((p:ℝ)-2) := by
  classical
  let X:ℕ→ℝ := fun p=>(e p:ℝ)*((p:ℝ)-2)/((p:ℝ)-1)
  let E : (Σ _ : P,ℕ) ↪ AreaSegment :=
    ⟨fun q=>⟨(q.1.val,q.2+1),(hP _ q.1.property).1,(hP _ q.1.property).2,by omega⟩,
     fun a b h=>by
      have h' := congrArg Subtype.val h
      have hp := congrArg Prod.fst h'
      have hn := congrArg Prod.snd h'
      have he:a.1=b.1:=Subtype.ext hp
      cases a with | mk a n =>
        cases b with | mk b m =>
          dsimp at he hn
          subst b
          have hn':n=m:=by omega
          subst m
          rfl⟩
  let U:Finset AreaSegment:=(univ.sigma (fun p:P=>range (e p.val))).map E
  let f:AreaSegment→ℝ:=fun q=>prefixFraction (X q.val.1) (q.val.2-1)
  have hsum (g:ℕ→ℕ→ℝ) :
      (∑ q∈U,g q.val.1 (q.val.2-1))=
        ∑ p∈P,∑ n∈range (e p),g p n := by
    unfold U
    rw [sum_map,Finset.sum_sigma]
    change (∑ p:P,∑ n∈range (e p.val),g p.val (n+1-1))=_
    simp only [Nat.add_sub_cancel_right]
    rw [Finset.univ_eq_attach P]
    exact sum_attach P (fun p=>∑ n∈range (e p),g p n)
  have hX (p:ℕ) (hp:p∈P) : 0≤X p∧X p≤e p := by
    have hh:(5:ℝ)≤(p:ℝ):=by exact_mod_cast (hP p hp).2
    have h1:0<(p:ℝ)-1:=by linarith
    have h2:0≤(p:ℝ)-2:=by linarith
    refine ⟨div_nonneg (mul_nonneg (by positivity) h2) h1.le,?_⟩
    apply (div_le_iff₀ h1).mpr
    nlinarith
  have hUcost:(∑ q∈U,areaSegmentCost q*f q)≤s:=by
    have hsum' : (∑ q∈U,areaSegmentCost q*f q)=
        ∑ p∈P,∑ n∈range (e p),((p:ℝ)-1)*prefixFraction (X p) n := by
      change (∑ q∈U,((q.val.1:ℝ)-1)*prefixFraction (X q.val.1) (q.val.2-1))=_
      exact hsum (fun p n=>((p:ℝ)-1)*prefixFraction (X p) n)
    rw [hsum']
    apply le_trans _ hcost
    apply sum_le_sum
    intro p hp
    rw [←mul_sum,prefixFraction_sum _ (hX p hp).1,min_eq_right (hX p hp).2]
    have hp1:((p:ℝ)-1)≠0:=by
      have hh:(5:ℝ)≤(p:ℝ):=by exact_mod_cast (hP p hp).2
      linarith
    unfold X
    field_simp
    linarith
  let H:=∑ q∈U,areaSegmentGain q*f q
  have hmem:H∈areaHeights s:=by
    refine ⟨U,f,fun q _=>prefixFraction_bounds _ _,hUcost.trans (le_max_left _ _),rfl⟩
  have hHeight:H≤areaHeight s:=le_csSup (areaHeights_bddAbove s) hmem
  have hH : H=∑ p∈P,∑ n∈range (e p),segmentGain (n+1)*prefixFraction (X p) n := by
    unfold H U
    rw [sum_map,Finset.sum_sigma]
    change (∑ p:P,∑ n∈range (e p.val),segmentGain (n+1)*prefixFraction (X p.val) (n+1-1))=_
    simp only [Nat.add_sub_cancel_right]
    rw [Finset.univ_eq_attach P]
    exact sum_attach P (fun p=>∑ n∈range (e p),segmentGain (n+1)*prefixFraction (X p) n)
  have hbound : (∑ p∈P,Real.log ((e p:ℝ)+1))≤H+∑ p∈P,1/((p:ℝ)-2) := by
    rw [hH,←sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have hh:=prefixFraction_rise_loss p (e p) (hP p hp).2
    change Real.log ((e p:ℝ)+1)-(∑ n∈range (e p),segmentGain (n+1)*prefixFraction (X p) n)≤_ at hh
    linarith
  linarith

end Erdos1189
