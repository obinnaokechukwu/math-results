module
public import SharpSparseBases.UnweightedOverlap
public import SharpSparseBases.WitnessRetention
import all SharpSparseBases.WitnessGreedy
import all SharpSparseBases.WitnessProbability

/-! # A genuine common-row box of small cost -/
@[expose] public section
namespace SharpSparseBases
universe u
variable {X A Last : Type u} {d : ℕ} {Z : Fin d → Type u}
variable [Fintype A] [DecidableEq Last]

/-- Actual incidences in the pivot column set, with opposite rows distinct by
injectivity in the row coordinate for a fixed symbol and intermediate tuple. -/
noncomputable def pivotIncidences (T : SolvedTable X A Z Last) (x : X) (z : Tuple Z)
    (rows : Finset X) (a : A) : Finset {l // l ∈ rowOutputs T x z} :=
  by classical exact Finset.univ.filter (fun l => ∃ y∈rows, T.F y a z = l.val)

theorem pivotIncidences_card (T : SolvedTable X A Z Last) (x : X) (z : Tuple Z)
    (rows : Finset X) (a : A) :
    (pivotIncidences T x z rows a).card =
      (rows.filter fun y => T.F y a z ∈ rowOutputs T x z).card := by
  classical
  let S := rows.filter fun y => T.F y a z ∈ rowOutputs T x z
  let e : {y // y∈S} ↪ {l // l ∈ rowOutputs T x z} :=
    ⟨fun y => ⟨T.F y.val a z,(Finset.mem_filter.mp y.property).2⟩, by
      intro y y' he
      exact Subtype.ext (T.injective_row a z (congrArg Subtype.val he))⟩
  have he : S.attach.map e = pivotIncidences T x z rows a := by
    ext l
    simp only [pivotIncidences,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,Finset.mem_attach]
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨y.val,(Finset.mem_filter.mp y.property).1,congrArg Subtype.val hy⟩
    · rintro ⟨y,hy,he⟩
      have hm : y ∈ S := Finset.mem_filter.mpr ⟨hy,he.symm ▸ l.property⟩
      exact ⟨⟨y,hm⟩,Subtype.ext he⟩
  rw [←he,Finset.card_map,Finset.card_attach]

theorem pivotIncidences_card_le (T : SolvedTable X A Z Last) (x : X) (z : Tuple Z)
    (rows : Finset X) (a : A) : (pivotIncidences T x z rows a).card ≤ rows.card := by
  rw [pivotIncidences_card]
  exact Finset.card_filter_le _ _

/-- The total of the actual incidence column cardinalities counts each row
intersection exactly once. -/
theorem pivotIncidences_sum (T : SolvedTable X A Z Last) (x : X) (z : Tuple Z)
    (rows : Finset X) : (∑ a : A,(pivotIncidences T x z rows a).card) =
      ∑ y ∈ rows,(rowOutputs T x z ∩ rowOutputs T y z).card := by
  classical
  simp only [pivotIncidences_card]
  have hf (a : A) : (rows.filter fun y => T.F y a z ∈ rowOutputs T x z).card =
      ∑ y ∈ rows, if T.F y a z ∈ rowOutputs T x z then 1 else 0 := by
    rw [←Finset.sum_filter]
    simp
  simp only [hf]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [←Finset.sum_filter]
  let S := (Finset.univ : Finset A).filter fun a => T.F y a z ∈ rowOutputs T x z
  have he : S.image (fun a => T.F y a z) = rowOutputs T x z ∩ rowOutputs T y z := by
    ext l
    constructor
    · intro hl
      obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hl
      exact Finset.mem_inter.mpr ⟨he ▸ (Finset.mem_filter.mp ha).2,
        Finset.mem_image.mpr ⟨a,Finset.mem_univ _,he⟩⟩
    · intro hl
      obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hl
      obtain ⟨a,_,he⟩ := Finset.mem_image.mp hb
      exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm ▸ ha⟩,he⟩
  rw [←he,Finset.card_image_of_injective _ (T.injective_target y z)]
  simp [S]

/-- A genuine subset of the pivot coordinates hits a symbol exactly when one
of the chosen rows displays it there (with the common intermediate tuple). -/
noncomputable def pivotCovered (T : SolvedTable X A Z Last) (x : X) (z : Tuple Z)
    (rows : Finset X) (columns : Finset {l // l ∈ rowOutputs T x z}) : Finset A :=
  by classical exact Finset.univ.filter fun a => (pivotIncidences T x z rows a ∩ columns).Nonempty

theorem pivotCovered_mem (T : SolvedTable X A Z Last) (x : X) (z : Tuple Z)
    (rows : Finset X) (columns : Finset {l // l ∈ rowOutputs T x z}) (a : A) :
    a ∈ pivotCovered T x z rows columns ↔ ∃ y∈rows, ∃ l∈columns, T.F y a z = l.val := by
  classical
  simp only [pivotCovered,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨l,hl⟩
    obtain ⟨hL,hC⟩ := Finset.mem_inter.mp hl
    obtain ⟨y,hy,h⟩ := (Finset.mem_filter.mp hL).2
    exact ⟨y,hy,l,hC,h⟩
  · rintro ⟨y,hy,l,hl,h⟩
    exact ⟨l,Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,h⟩,hl⟩⟩

theorem pivotCovered_expectation [Nonempty A] (T : SolvedTable X A Z Last)
    (x : X) (z : Tuple Z) (rows : Finset X) {s : ℕ} (hs : 0 < s) (hrows : rows.card=s)
    (H : ℝ) (hgood : ∀ y∈rows, H/2 ≤ ((rowOutputs T x z ∩ rowOutputs T y z).card : ℝ)) :
    H/4 ≤ uniformMean (fun draw : {l // l ∈ rowOutputs T x z}→Fin s =>
      ((pivotCovered T x z rows (retainedColumns hs draw)).card : ℝ)) := by
  classical
  have he (draw : {l // l ∈ rowOutputs T x z}→Fin s) :
      ((pivotCovered T x z rows (retainedColumns hs draw)).card : ℝ) =
        ∑ a : A, if (pivotIncidences T x z rows a ∩ retainedColumns hs draw).Nonempty then (1:ℝ) else 0 := by
    rw [←Finset.sum_filter]
    simp [pivotCovered]
  simp only [he,uniformMean_sum]
  have hprob (a : A) :
      ((pivotIncidences T x z rows a).card : ℝ)/(2*s) ≤
        uniformMean (fun draw : {l // l ∈ rowOutputs T x z}→Fin s =>
          if (pivotIncidences T x z rows a ∩ retainedColumns hs draw).Nonempty then (1:ℝ) else 0) := by
    have h := retained_some_prob_ge hs (pivotIncidences T x z rows a)
      (hrows ▸ pivotIncidences_card_le T x z rows a)
    have he : uniformProb (fun draw : {l // l ∈ rowOutputs T x z}→Fin s =>
        (pivotIncidences T x z rows a ∩ retainedColumns hs draw).Nonempty) =
        uniformMean (fun draw => if (pivotIncidences T x z rows a ∩ retainedColumns hs draw).Nonempty then (1:ℝ) else 0) := by
      unfold uniformProb uniformMean
      congr 1
      apply Finset.sum_congr rfl
      intro draw _
      by_cases h' : (pivotIncidences T x z rows a ∩ retainedColumns hs draw).Nonempty <;> simp [h']
    exact he ▸ h
  apply le_trans _ (Finset.sum_le_sum (fun a _ => hprob a))
  rw [←Finset.sum_div,←Nat.cast_sum,pivotIncidences_sum,Nat.cast_sum]
  have hpos : 0 < 2*(s:ℝ) := by exact_mod_cast Nat.mul_pos (by decide : 0<2) hs
  apply (le_div_iff₀ hpos).mpr
  have hsum : (s:ℝ)*(H/2) ≤ ∑ y∈rows, ((rowOutputs T x z ∩ rowOutputs T y z).card : ℝ) := by
    simpa [hrows] using (Finset.sum_le_sum (s:=rows) (f:=fun _ => H/2)
      (g:=fun y => ((rowOutputs T x z ∩ rowOutputs T y z).card : ℝ)) hgood)
  linarith

/-- A finite outcome with positive benefit has cost-to-benefit ratio no greater
than the ratio of the actual finite expected costs and benefits. -/
theorem exists_cost_coverage_ratio {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (c u : Ω→ℝ) (hC : ∀ w, 0≤c w) (hU : ∀ w,0≤u w) (L : ℝ)
    (hmean : 0 < uniformMean u) (hbound : uniformMean c ≤ L*uniformMean u) :
    ∃ w, 0<u w ∧ c w ≤ L*u w := by
  classical
  have hN : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  by_contra! h
  have hh (w : Ω) : L*u w ≤ c w := by
    by_cases hw : 0<u w
    · exact (h w hw).le
    · have he : u w=0 := by linarith [hU w]
      simpa [he] using hC w
  have hex : ∃ w, 0<u w := by
    by_contra! hn
    have hzero : u = fun _ => 0 := funext fun w => le_antisymm (hn w) (hU w)
    rw [hzero,uniformMean_const] at hmean
    linarith
  obtain ⟨w,hw⟩ := hex
  have hlt : (∑ w, L*u w) < ∑ w, c w := Finset.sum_lt_sum
    (fun w _ => hh w) ⟨w,Finset.mem_univ _,h w hw⟩
  unfold uniformMean at hbound
  rw [← Finset.mul_sum] at hlt
  have hbound' := (div_le_iff₀ hN).mp hbound
  field_simp [hN.ne'] at hbound'
  nlinarith only [hlt,hbound']

/-- Source common-row bound for a fixed set of s good rows; the last-axis
column list is actually retained inside the pivot's neighborhood. -/
theorem pivot_good_rows [Nonempty A] (T : SolvedTable X A Z Last)
    (x : X) (z : Tuple Z) (rows : Finset X) {s : ℕ} (hs : 0 < s) (hrows : rows.card=s)
    (H W : ℝ) (hH : 0 < H) (hW : 1 ≤ W)
    (hgood : ∀ y∈rows, H/2 ≤ ((rowOutputs T x z ∩ rowOutputs T y z).card : ℝ)) :
    ∃ cols : Finset {l // l∈rowOutputs T x z},
      0 < (pivotCovered T x z rows cols).card ∧
      ((s:ℝ)+W*(d+(cols.card:ℝ))) ≤
        (4/H*((s:ℝ)+W*(d+(Fintype.card A:ℝ)/s))) *
          (pivotCovered T x z rows cols).card := by
  classical
  let I := {l // l∈rowOutputs T x z}
  let Ω := I→Fin s
  let _ : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  let c (draw : Ω) : ℝ := (s:ℝ)+W*(d+((retainedColumns hs draw).card:ℝ))
  let u (draw : Ω) : ℝ := ((pivotCovered T x z rows (retainedColumns hs draw)).card:ℝ)
  let L : ℝ := 4/H*((s:ℝ)+W*(d+(Fintype.card A:ℝ)/s))
  have hu : H/4 ≤ uniformMean u := pivotCovered_expectation T x z rows hs hrows H hgood
  have hC : ∀ w, 0≤c w := fun w => by dsimp [c]; positivity
  have hU : ∀ w, 0≤u w := fun w => Nat.cast_nonneg _
  have hret : uniformMean (fun draw : Ω => ((retainedColumns hs draw).card:ℝ)) =
      (Fintype.card A:ℝ)/s := by
    have h := retained_hit_mean (I:=I) hs (Finset.univ : Finset I)
    have hI : Fintype.card I = Fintype.card A := by
      rw [Fintype.card_coe,card_rowOutputs]
    simpa [hI] using h
  have hc : uniformMean c = (s:ℝ)+W*(d+(Fintype.card A:ℝ)/s) := by
    have hN : 0<(Fintype.card Ω:ℝ) := by exact_mod_cast Fintype.card_pos
    have h := hret
    unfold uniformMean at *
    unfold c
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [←Finset.mul_sum]
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    apply (div_eq_iff hN.ne').mpr
    have h' := (div_eq_iff hN.ne').mp h
    rw [show (∑ ω : Ω, ((retainedColumns hs ω).card : ℝ)) = (Fintype.card A:ℝ)/s*(Fintype.card Ω:ℝ) from h']
    ring
  have hL : 0≤L := by dsimp [L]; positivity
  have hLC : L*(H/4) = uniformMean c := by
    rw [hc]
    unfold L
    field_simp [hH.ne']
  have hbound : uniformMean c ≤ L*uniformMean u :=
    hLC ▸ mul_le_mul_of_nonneg_left hu hL
  obtain ⟨draw,hd,hd'⟩ := exists_cost_coverage_ratio c u hC hU L (by linarith) hbound
  exact ⟨retainedColumns hs draw,by unfold u at hd; exact_mod_cast hd,hd'⟩

/-- Literal common-row pivot for every admissible integer 1≤s≤SH/(2r). -/
theorem commonRow_pivot [Nonempty A] [Fintype (Tuple Z)] [Nonempty (Tuple Z)] [DecidableEq X]
    (T : SolvedTable X A Z Last) (x : X) (neighbors : Finset X)
    (H W : ℝ) (hH : 0<H) (hW : 1≤W) (hG : ∀ y∈neighbors,H<overlapTotal T x y)
    {s : ℕ} (hs : 0<s) (hs' : (s:ℝ) ≤ (neighbors.card:ℝ)*H/(2*Fintype.card A)) :
    ∃ (z : Tuple Z) (rows : Finset X) (cols : Finset {l // l∈rowOutputs T x z}),
      rows ⊆ neighbors ∧ rows.card=s ∧ 0 < (pivotCovered T x z rows cols).card ∧
      ((s:ℝ)+W*(d+(cols.card:ℝ))) ≤
        (4/H*((s:ℝ)+W*(d+(Fintype.card A:ℝ)/s))) * (pivotCovered T x z rows cols).card := by
  classical
  obtain ⟨z,hz⟩ := commonRow_choose_intermediate T x neighbors H hH.le hG
  have he := hs'.trans (commonRow_many_good T x z neighbors H hH.le hz)
  have he' : s ≤ (neighbors.filter fun y => H/2 ≤ ((rowOutputs T x z ∩ rowOutputs T y z).card : ℝ)).card := by
    exact_mod_cast he
  obtain ⟨rows,hrows,hcard⟩ := Finset.exists_subset_card_eq he'
  obtain ⟨cols,hpos,hcost⟩ := pivot_good_rows T x z rows hs hcard H W hH hW
    (fun y hy => (Finset.mem_filter.mp (hrows hy)).2)
  exact ⟨z,rows,cols,hrows.trans (Finset.filter_subset _ _),hcard,hpos,hcost⟩

/-- The d=1 paper case has no intermediate coordinates: every sufficiently
overlapping neighbor qualifies, so every s≤S is allowed. -/
theorem commonRow_pivot_no_intermediate [Nonempty A] [Fintype (Tuple Z)]
    [Nonempty (Tuple Z)] [Subsingleton (Tuple Z)] [DecidableEq X]
    (T : SolvedTable X A Z Last) (x : X) (neighbors : Finset X)
    (H W : ℝ) (hH : 0<H) (hW : 1≤W) (hG : ∀ y∈neighbors,H<overlapTotal T x y)
    {s : ℕ} (hs : 0<s) (hs' : s ≤ neighbors.card) :
    ∃ (z : Tuple Z) (rows : Finset X) (cols : Finset {l // l∈rowOutputs T x z}),
      rows ⊆ neighbors ∧ rows.card=s ∧ 0 < (pivotCovered T x z rows cols).card ∧
      ((s:ℝ)+W*(d+(cols.card:ℝ))) ≤
        (4/H*((s:ℝ)+W*(d+(Fintype.card A:ℝ)/s))) * (pivotCovered T x z rows cols).card := by
  classical
  let z : Tuple Z := Classical.choice inferInstance
  have he (y : X) : overlapTotal T x y =
      ((rowOutputs T x z ∩ rowOutputs T y z).card : ℝ) := by
    rw [overlapTotal_eq_inter_expectation]
    have hf : (fun t : Tuple Z => ((rowOutputs T x t ∩ rowOutputs T y t).card : ℝ)) =
        (fun _ => ((rowOutputs T x z ∩ rowOutputs T y z).card : ℝ)) :=
      funext fun t => by rw [Subsingleton.elim t z]
    rw [hf,uniformMean_const]
  obtain ⟨rows,hrows,hcard⟩ := Finset.exists_subset_card_eq hs'
  have hg : ∀ y∈rows, H/2 ≤ ((rowOutputs T x z ∩ rowOutputs T y z).card : ℝ) := by
    intro y hy
    have h := hG y (hrows hy)
    rw [he] at h
    linarith
  obtain ⟨cols,hpos,hcost⟩ := pivot_good_rows T x z rows hs hcard H W hH hW hg
  exact ⟨z,rows,cols,hrows,hcard,hpos,hcost⟩

end SharpSparseBases
