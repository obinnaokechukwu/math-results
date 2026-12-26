module
public import SharpSparseBases.WeightedGrid
public import SharpSparseBases.WitnessRetention
public import SharpSparseBases.UnweightedPivot
import all SharpSparseBases.WitnessProbability
import Mathlib.Tactic

/-! # Actual common-tuple pivot selection -/
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases
universe u

section Pivot
variable {X Y I : Type u} [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I]

def commonTupleColumns (sites : X→Finset (I×Y)) (x x' : X) (i : I) : Finset Y :=
  Finset.univ.filter (fun y=>(i,y)∈sites x ∧ (i,y)∈sites x')

omit [DecidableEq X] in
/-- The actual common-index coincidence count can be averaged over all tuples. -/
theorem common_tuple_pigeonhole (sites : X→Finset (I×Y)) (x : X)
    (S : Finset X) (H : ℝ)
    (h : (Fintype.card I:ℝ)*H < ∑ x'∈S,∑ i,((commonTupleColumns sites x x' i).card:ℝ)) :
    ∃ i, H < ∑ x'∈S,((commonTupleColumns sites x x' i).card:ℝ) := by
  classical
  by_contra! hn
  rw [Finset.sum_comm] at h
  have hb : (∑ i,∑ x'∈S,((commonTupleColumns sites x x' i).card:ℝ)) ≤ ∑ _ : I,H :=
    Finset.sum_le_sum (fun i _=>hn i)
  simp at hb
  exact (not_lt_of_ge hb) h

omit [DecidableEq X] [Fintype I] in
/-- A bounded intersection size turns the total count at one tuple
into many actual neighbors of size at least half the target. -/
theorem pivot_large_neighbors (sites : X→Finset (I×Y)) (x : X) (S : Finset X)
    (i : I) (H r : ℝ) (hH : 0≤H) (_hr : 0≤r)
    (hcap : ∀ x'∈S, ((commonTupleColumns sites x x' i).card:ℝ)≤r)
    (htotal : (S.card:ℝ)*H ≤ ∑ x'∈S,((commonTupleColumns sites x x' i).card:ℝ)) :
    (S.card:ℝ)*H/2 ≤ ((S.filter (fun x'=>H/2≤(commonTupleColumns sites x x' i).card)).card:ℝ)*r := by
  classical
  let S' := S.filter (fun x'=>H/2≤(commonTupleColumns sites x x' i).card)
  have hsplit := Finset.sum_filter_add_sum_filter_not S
    (fun x'=>H/2≤(commonTupleColumns sites x x' i).card)
    (fun x'=>((commonTupleColumns sites x x' i).card:ℝ))
  have h1 : (∑ x'∈S',((commonTupleColumns sites x x' i).card:ℝ)) ≤ (S'.card:ℝ)*r := by
    calc
      _ ≤ ∑ x'∈S',r := Finset.sum_le_sum (fun x' hx'=>hcap x' (Finset.mem_filter.mp hx').1)
      _ = _ := by simp
  have h2 : (∑ x'∈S.filter (fun x'=>¬H/2≤(commonTupleColumns sites x x' i).card),
      ((commonTupleColumns sites x x' i).card:ℝ))≤(S.card:ℝ)*(H/2) := by
    calc
      _ ≤ ∑ _x'∈S.filter (fun x'=>¬H/2≤(commonTupleColumns sites x x' i).card),H/2 :=
        Finset.sum_le_sum (fun x' hx'=>le_of_lt (not_le.mp (Finset.mem_filter.mp hx').2))
      _ = ((S.filter (fun x'=>¬H/2≤(commonTupleColumns sites x x' i).card)).card:ℝ)*(H/2) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
  change (S.card:ℝ)*H/2 ≤ (S'.card:ℝ)*r
  change (∑ x'∈S',_) + _ = _ at hsplit
  linarith

end Pivot
section WeightedSampling
variable {X Y C : Type u} {d : ℕ} {Z : Fin d→Type u}
  [Fintype C] [DecidableEq Y] [DecidableEq X] [∀ i,DecidableEq (Z i)]

/-- Restrict the actual marked incidences to occupied pivot columns and selected rows. -/
noncomputable def weightedPivotMarks (E : C→Finset (GridCell X Y Z)) (z : GridTuple Z)
    (rows : Finset X) (P : Finset Y) (c : C) : Finset {y // y∈P} :=
  by classical exact Finset.univ.filter (fun y=>∃ x∈rows,(x,z,y.val)∈E c)

omit [Fintype C] in
theorem weightedPivotMarks_card_le {E : C→Finset (GridCell X Y Z)}
    (hL : PartialGridLatin E) (z : GridTuple Z) (rows : Finset X) (P : Finset Y) (c : C) :
    (weightedPivotMarks E z rows P c).card≤rows.card := by
  classical
  let S := weightedPivotMarks E z rows P c
  have h (y : {y // y∈S}) : ∃ x∈rows,(x,z,y.val.val)∈E c :=
    (Finset.mem_filter.mp y.property).2
  let f : {y // y∈S}→{x // x∈rows} :=
    fun y=>⟨(h y).choose,(h y).choose_spec.1⟩
  have hi : Function.Injective f := by
    intro y y' he
    have hx := congrArg Subtype.val he
    change (h y).choose=(h y').choose at hx
    have h1 := (h y).choose_spec.2
    have h2 := (h y').choose_spec.2
    rw [←hx] at h2
    exact Subtype.ext (Subtype.ext (hL.last_unique c _ z _ _ h1 h2))
  simpa [S] using Fintype.card_le_of_injective f hi

noncomputable def weightedPivotCovered (E : C→Finset (GridCell X Y Z)) (z : GridTuple Z)
    (rows : Finset X) (P : Finset Y) (D : Finset {y // y∈P}) : Finset C :=
  by classical exact Finset.univ.filter (fun c=>(weightedPivotMarks E z rows P c∩D).Nonempty)

/-- The true Bernoulli pivot coverage mean; all mark multiplicities count,
and the covered marks themselves are counted only once. -/
theorem weightedPivotCovered_mean {E : C→Finset (GridCell X Y Z)} (hL : PartialGridLatin E)
    (z : GridTuple Z) (rows : Finset X) (P : Finset Y) {s : ℕ} (hs : 0<s)
    (hrows : rows.card=s) :
    (∑ c : C,((weightedPivotMarks E z rows P c).card:ℝ))/(2*s) ≤
      uniformMean (fun draw : {y // y∈P}→Fin s =>
        ((weightedPivotCovered E z rows P (retainedColumns hs draw)).card:ℝ)) := by
  classical
  have he (draw : {y // y∈P}→Fin s) :
      ((weightedPivotCovered E z rows P (retainedColumns hs draw)).card:ℝ)=
        ∑ c : C,if (weightedPivotMarks E z rows P c∩retainedColumns hs draw).Nonempty
          then (1:ℝ) else 0 := by
    rw [←Finset.sum_filter]
    simp [weightedPivotCovered]
  simp only [he,uniformMean_sum,Finset.sum_div]
  apply Finset.sum_le_sum
  intro c _
  have h := retained_some_prob_ge hs (weightedPivotMarks E z rows P c)
    (hrows ▸ weightedPivotMarks_card_le hL z rows P c)
  have he' : uniformProb (fun draw : {y // y∈P}→Fin s=>
      (weightedPivotMarks E z rows P c∩retainedColumns hs draw).Nonempty)=
      uniformMean (fun draw : {y // y∈P}→Fin s=>
        if (weightedPivotMarks E z rows P c∩retainedColumns hs draw).Nonempty then (1:ℝ) else 0) := by
    unfold uniformProb
    congr 1
    funext draw
    split <;> simp_all
  exact he' ▸ h

/-- Distinct actual row-column incidences inject into distinct marked columns:
pick any carried mark; row injectivity prevents double counting for a mark. -/
theorem weightedPivot_incidence_bound {E : C→Finset (GridCell X Y Z)}
    (hL : PartialGridLatin E) (z : GridTuple Z) (rows : Finset X) (P : Finset Y) :
    (∑ x∈rows,(P.filter (fun y=>(x,z,y)∈MarkedCells E)).card) ≤
      ∑ c : C,(weightedPivotMarks E z rows P c).card := by
  classical
  let A := rows.sigma (fun x=>P.filter (fun y=>(x,z,y)∈MarkedCells E))
  let B := (Finset.univ : Finset C).sigma (fun c=>weightedPivotMarks E z rows P c)
  have h (a : {a // a∈A}) : ∃ c,(a.val.1,z,a.val.2)∈E c := by
    have hm := (Finset.mem_filter.mp (Finset.mem_sigma.mp a.property).2).2
    obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp hm
    exact ⟨c,hc⟩
  let f : {a // a∈A}→{b // b∈B} := fun a=>
    ⟨⟨(h a).choose,⟨a.val.2,(Finset.mem_filter.mp (Finset.mem_sigma.mp a.property).2).1⟩⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        a.val.1,(Finset.mem_sigma.mp a.property).1,(h a).choose_spec⟩⟩⟩
  have hi : Function.Injective f := by
    intro a a' he
    have hh := congrArg Subtype.val he
    have hc : (h a).choose=(h a').choose := congrArg Sigma.fst hh
    have hy : a.val.2=a'.val.2 := congrArg (fun p : Σ _c : C,{y // y∈P}=>p.2.val) hh
    have hm := (h a').choose_spec
    rw [←hc,←hy] at hm
    have hx := hL.row_unique (h a).choose _ _ z _ (h a).choose_spec hm
    apply Subtype.ext
    exact Sigma.ext hx (heq_of_eq hy)
  have hh := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe,Fintype.card_coe] at hh
  change (rows.sigma _).card ≤ ((Finset.univ : Finset C).sigma _).card at hh
  rw [Finset.card_sigma,Finset.card_sigma] at hh
  exact hh

/-- The source pivot bound, with actual rows and actual last columns.
The common intermediate tuple is fixed; every covered mark has a true cell. -/
theorem weightedPivot_cost {E : C→Finset (GridCell X Y Z)} (hL : PartialGridLatin E)
    (z : GridTuple Z) (rows : Finset X) (P : Finset Y) {s : ℕ} (hs : 0<s)
    (hrows : rows.card=s) (H W r : ℝ) (hH : 0<H) (hW : 0≤W)
    (hr : (P.card:ℝ)≤r)
    (hgood : ∀ x∈rows,H/2≤((P.filter (fun y=>(x,z,y)∈MarkedCells E)).card:ℝ)) :
    ∃ cols : Finset {y // y∈P},
      0<(weightedPivotCovered E z rows P cols).card ∧
      ((s:ℝ)+W*(d+(cols.card:ℝ))) ≤
        (4/H*((s:ℝ)+W*(d+r/s)))*(weightedPivotCovered E z rows P cols).card := by
  classical
  let I := {y // y∈P}
  let Ω := I→Fin s
  let _ : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  let c (draw : Ω) : ℝ := (s:ℝ)+W*(d+((retainedColumns hs draw).card:ℝ))
  let u (draw : Ω) : ℝ := ((weightedPivotCovered E z rows P (retainedColumns hs draw)).card:ℝ)
  let L : ℝ := 4/H*((s:ℝ)+W*(d+r/s))
  have hsum : (s:ℝ)*(H/2) ≤ ∑ x∈rows,((P.filter (fun y=>(x,z,y)∈MarkedCells E)).card:ℝ) := by
    simpa [hrows] using (Finset.sum_le_sum (s:=rows) (f:=fun _=>H/2)
      (g:=fun x=>((P.filter (fun y=>(x,z,y)∈MarkedCells E)).card:ℝ)) hgood)
  have hi : (∑ x∈rows,((P.filter (fun y=>(x,z,y)∈MarkedCells E)).card:ℝ)) ≤
      ∑ c : C,((weightedPivotMarks E z rows P c).card:ℝ) := by
    exact_mod_cast weightedPivot_incidence_bound hL z rows P
  have hp : 0<(2:ℝ)*s := by positivity
  have hu : H/4≤uniformMean u := by
    apply le_trans _ (weightedPivotCovered_mean hL z rows P hs hrows)
    apply (le_div_iff₀ hp).mpr
    linarith only [hsum,hi]
  have hC : ∀ w,0≤c w := fun w=>by dsimp [c]; positivity
  have hU : ∀ w,0≤u w := fun w=>Nat.cast_nonneg _
  have hret : uniformMean (fun draw : Ω=>((retainedColumns hs draw).card:ℝ))=(P.card:ℝ)/s := by
    have h := retained_hit_mean (I:=I) hs (Finset.univ : Finset I)
    have hI : Fintype.card I=P.card := Fintype.card_coe _
    simpa [hI] using h
  have hc : uniformMean c=(s:ℝ)+W*(d+(P.card:ℝ)/s) := by
    have hN : 0<(Fintype.card Ω:ℝ) := by exact_mod_cast Fintype.card_pos
    have h := hret
    unfold uniformMean at *
    unfold c
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [←Finset.mul_sum]
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    apply (div_eq_iff hN.ne').mpr
    have h' := (div_eq_iff hN.ne').mp h
    rw [show (∑ ω : Ω,((retainedColumns hs ω).card:ℝ))=(P.card:ℝ)/s*(Fintype.card Ω:ℝ) from h']
    ring
  have hR : 0≤r := (Nat.cast_nonneg _).trans hr
  have hL' : 0≤L := by dsimp [L]; positivity
  have hLC : L*(H/4)=(s:ℝ)+W*(d+r/s) := by
    unfold L
    field_simp [hH.ne']
  have hbound : uniformMean c ≤ L*uniformMean u := by
    calc
      _ ≤ L*(H/4) := by
        rw [hc,hLC]
        gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left hu hL'
  obtain ⟨draw,hd,hd'⟩ := exists_cost_coverage_ratio c u hC hU L (by linarith) hbound
  exact ⟨retainedColumns hs draw,by unfold u at hd; exact_mod_cast hd,hd'⟩

end WeightedSampling
end SharpSparseBases
