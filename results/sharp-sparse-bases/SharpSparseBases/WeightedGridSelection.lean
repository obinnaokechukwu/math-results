module
public import SharpSparseBases.WeightedGridMatching
import all SharpSparseBases.WitnessProbability
import Mathlib.Tactic

/-! # One actual simultaneous score-good grid -/
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases
universe u
variable {d : ℕ} {X Y C : Type u} {Z : Fin d→Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype C]
  [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)] [∀ i,Nonempty (Z i)] {b : Fin d→ℕ}

noncomputable def gridScore (F : Finset (GridCell X Y Z)) (g : GridDraw Z b)
    (a : ℕ) (B RT : ℝ) : ℝ :=
  (totalRawSites F g:ℝ)-(totalWithinCollisions F g:ℝ)-
    RT*(∑ x : X,∑ x' : X,∑ i : Fin d,
      if x≠x' then (crossLists F g x x' i a).card/B else 0)

theorem gridScore_mean_ge {E : C→Finset (GridCell X Y Z)} (hL : PartialGridLatin E)
    (F : Finset (GridCell X Y Z)) (hF : F⊆MarkedCells E)
    (a : ℕ) (B : ℝ) (hB : 0<B) (q : ℝ) (hq : 0≤q)
    (hZ : ∀ i,1/(Fintype.card (Z i):ℝ)≤q) :
    let R : ℝ := Fintype.card X
    let T : ℝ := (Fintype.card C:ℝ)*Fintype.card (GridIndex b)
    (Fintype.card (GridIndex b):ℝ)*F.card/Fintype.card (GridTuple Z) -
      R*T^2*q - R*T*(R^2*d*((T^2*q)^a/B)) ≤
      uniformMean (fun g : GridDraw Z b=>gridScore F g a B (R*T)) := by
  classical
  dsimp
  let R : ℝ := Fintype.card X
  let T : ℝ := (Fintype.card C:ℝ)*Fintype.card (GridIndex b)
  let f (g : GridDraw Z b) := (totalRawSites F g:ℝ)
  let c (g : GridDraw Z b) := (totalWithinCollisions F g:ℝ)
  let m (g : GridDraw Z b) := ∑ x : X,∑ x' : X,∑ i : Fin d,
    if x≠x' then (crossLists F g x x' i a).card/B else 0
  have hmean : uniformMean (fun g : GridDraw Z b=>gridScore F g a B (R*T))=
      uniformMean f - uniformMean c - R*T*uniformMean m := by
    change uniformMean (fun g=>f g-c g-R*T*m g)=_
    unfold uniformMean
    simp only [Finset.sum_sub_distrib,sub_div]
    rw [←Finset.mul_sum]
    ring
  have hm : uniformMean m≤R^2*d*((T^2*q)^a/B) := by
    unfold m
    simp_rw [uniformMean_sum]
    have hp (x x' : X) (i : Fin d) :
        uniformMean (fun g : GridDraw Z b=>if x≠x' then (crossLists F g x x' i a).card/B else 0)
          ≤ (T^2*q)^a/B := by
      by_cases h : x=x'
      · simp [h,uniformMean_const]
        positivity
      · simp only [ne_eq,h,not_false_eq_true,ite_true]
        have he : uniformMean (fun g : GridDraw Z b=>(crossLists F g x x' i a).card/B)=
            uniformMean (fun g : GridDraw Z b=>(crossLists F g x x' i a).card)/B := by
          unfold uniformMean
          rw [←Finset.sum_div]
          ring
        rw [he]
        exact div_le_div_of_nonneg_right (crossLists_mean_le hL F hF x x' i a q hq (hZ i)) hB.le
    calc
      _ ≤ ∑ _x : X,∑ _x' : X,∑ _i : Fin d,(T^2*q)^a/B :=
        Finset.sum_le_sum (fun x _=>Finset.sum_le_sum (fun x' _=>Finset.sum_le_sum (fun i _=>hp x x' i)))
      _ = _ := by simp [R]; ring
  have hf : uniformMean f=(Fintype.card (GridIndex b):ℝ)*F.card/Fintype.card (GridTuple Z) :=
     totalRawSites_mean F
  have hc : uniformMean c≤R*T^2*q := withinCollision_mean_le hL F hF q hq hZ
  change _ - R*T^2*q - R*T*(R^2*d*((T^2*q)^a/B)) ≤ uniformMean (fun g=>gridScore F g a B (R*T))
  rw [hmean,←hf]
  have hRT : 0≤R*T := by dsimp [R,T]; positivity
  linarith only [hc,mul_le_mul_of_nonneg_left hm hRT]

theorem exists_gridScore_ge_mean
    (F : Finset (GridCell X Y Z)) (a : ℕ) (B RT : ℝ) :
    ∃ g : GridDraw Z b, uniformMean (fun g : GridDraw Z b=>gridScore F g a B RT)≤gridScore F g a B RT := by
  classical
  by_contra! h
  have hpos : 0<(Fintype.card (GridDraw Z b):ℝ) := by exact_mod_cast Fintype.card_pos
  have hlt : (∑ g : GridDraw Z b,gridScore F g a B RT) <
      ∑ _g : GridDraw Z b,uniformMean (fun g=>gridScore F g a B RT) :=
    Finset.sum_lt_sum (fun g _=>(h g).le) ⟨Classical.arbitrary _,Finset.mem_univ _,h _⟩
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hlt
  unfold uniformMean at hlt
  rw [mul_div_cancel₀ _ hpos.ne'] at hlt
  exact (lt_irrefl _) hlt

/-- Full finite simultaneous grid lemma. The numerical hypotheses are
the explicit inequalities checked asymptotically in the manuscript:
positive score expectation, and enough available slots at each axis. -/
theorem grid_selection_actual {E : C→Finset (GridCell X Y Z)} (hL : PartialGridLatin E)
    (F : Finset (GridCell X Y Z)) (hF : F⊆MarkedCells E)
    (a k U : ℕ) (q H : ℝ) (hq : 0≤q) (hH : 0<H) (hk : 0<k)
    (hZ : ∀ i,1/(Fintype.card (Z i):ℝ)≤q)
    (hsize : ∀ i,k+a*(4*axisDegree b C i)≤U+1)
    (hscore :
      let R : ℝ := Fintype.card X
      let T : ℝ := (Fintype.card C:ℝ)*Fintype.card (GridIndex b)
      H ≤ (Fintype.card (GridIndex b):ℝ)*F.card/Fintype.card (GridTuple Z) -
        R*T^2*q - R*T*(R^2*d*((T^2*q)^a/(k:ℝ)^a))) :
    ∃ g : GridDraw Z b,∃ G : RetainedGrid F g,
      H≤(totalRetainedSites G:ℝ) ∧
      ∀ x x',x≠x'→∀ i,(gridBadColumns G x x' i).card≤U := by
  classical
  let R : ℝ := Fintype.card X
  let T : ℝ := (Fintype.card C:ℝ)*Fintype.card (GridIndex b)
  let B : ℝ := (k:ℝ)^a
  have hB : 0<B := by unfold B; positivity
  have hRT : 0≤R*T := by dsimp [R,T]; positivity
  obtain ⟨g,hg⟩ := exists_gridScore_ge_mean (b:=b) F a B (R*T)
  have he : H≤gridScore F g a B (R*T) :=
    hscore.trans ((gridScore_mean_ge hL F hF a B hB q hq hZ).trans hg)
  let pen := ∑ x : X,∑ x' : X,∑ i : Fin d,
    if x≠x' then (crossLists F g x x' i a).card/B else 0
  have hpen : 0≤pen := by
    unfold pen
    apply Finset.sum_nonneg
    intro x _
    apply Finset.sum_nonneg
    intro x' _
    apply Finset.sum_nonneg
    intro i _
    split <;> positivity
  have hZcap : (totalRawSites F g:ℝ)≤R*T := by
    unfold totalRawSites
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _x : X,T := by
        apply Finset.sum_le_sum
        intro x _
        dsimp [T]
        rw [gridIndex_card]
        exact_mod_cast rawRowSites_card g hL hF x
      _ = _ := by simp [R]
  change H≤(totalRawSites F g:ℝ)-(totalWithinCollisions F g:ℝ)-R*T*pen at he
  have hpenlt : pen<1 := by
    by_contra! hh
    have hp := mul_le_mul_of_nonneg_left hh hRT
    linarith only [he,hZcap,hH,hp,(Nat.cast_nonneg (α:=ℝ) (totalWithinCollisions F g))]
  obtain ⟨G,hG⟩ := trim_grid_sites F g
  refine ⟨g,G,?_,?_⟩
  · have hcast : (totalRawSites F g:ℝ)≤(totalRetainedSites G:ℝ)+(totalWithinCollisions F g:ℝ) := by exact_mod_cast hG
    linarith only [he,hcast,mul_nonneg hRT hpen]
  · intro x x' hne i
    have hd : (crossLists F g x x' i a).card/B≤pen := by
      let term (w y : X) (j : Fin d) : ℝ :=
        if w≠y then (crossLists F g w y j a).card/B else 0
      have ht (w y : X) (j : Fin d) : 0≤term w y j := by
        unfold term
        split <;> positivity
      change _≤∑ w : X,∑ y : X,∑ j : Fin d,term w y j
      calc
        _ = term x x' i := by simp [term,hne]
        _ ≤ ∑ j : Fin d,term x x' j :=
          Finset.single_le_sum (f:=term x x') (fun j _=>ht x x' j) (Finset.mem_univ i)
        _ ≤ ∑ y : X,∑ j : Fin d,term x y j :=
          Finset.single_le_sum (f:=fun y=>∑ j : Fin d,term x y j)
            (fun y _=>Finset.sum_nonneg (fun j _=>ht x y j)) (Finset.mem_univ x')
        _ ≤ _ := Finset.single_le_sum (f:=fun w=>∑ y : X,∑ j : Fin d,term w y j)
          (fun w _=>Finset.sum_nonneg (fun y _=>Finset.sum_nonneg (fun j _=>ht w y j)))
          (Finset.mem_univ x)
    have hlt := (div_lt_iff₀ hB).mp (hd.trans_lt hpenlt)
    have hd' : (crossLists F g x x' i a).card<k^a := by
      rw [one_mul] at hlt
      change (↑(crossLists F g x x' i a).card:ℝ)<(k:ℝ)^a at hlt
      exact_mod_cast hlt
    exact gridBadColumns_bound hL hF G x x' i a k U (hsize i) hd'

end SharpSparseBases
