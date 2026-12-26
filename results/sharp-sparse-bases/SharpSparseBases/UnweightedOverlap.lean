module
public import SharpSparseBases.Tables
public import SharpSparseBases.WitnessProbability
import all SharpSparseBases.WitnessGreedy
import all SharpSparseBases.WitnessProbability

/-! # Actual overlaps among solved Latin rows -/
@[expose] public section
namespace SharpSparseBases
universe u
variable {X A Last : Type u} {d : ℕ} {Z : Fin d → Type u}

noncomputable def overlapG [Fintype (Tuple Z)] (T : SolvedTable X A Z Last)
    (x y : X) (a c : A) : ℝ :=
  uniformProb fun z => T.F x a z = T.F y c z

noncomputable def overlapTotal [Fintype A] [Fintype (Tuple Z)] (T : SolvedTable X A Z Last)
    (x y : X) : ℝ := ∑ a, ∑ c, overlapG T x y a c

def rowOutputs [Fintype A] [DecidableEq Last] (T : SolvedTable X A Z Last)
    (x : X) (z : Tuple Z) : Finset Last := Finset.univ.image (fun a => T.F x a z)

@[simp] theorem card_rowOutputs [Fintype A] [DecidableEq Last] (T : SolvedTable X A Z Last)
    (x : X) (z : Tuple Z) : (rowOutputs T x z).card = Fintype.card A := by
  rw [rowOutputs,Finset.card_image_of_injective _ (T.injective_target x z),Finset.card_univ]

theorem sum_indicator_le_one {I : Type u} [Fintype I] [DecidableEq I]
    (P : I → Prop) [DecidablePred P] (h : ∀ x y, P x → P y → x=y) :
    (∑ i, if P i then (1:ℝ) else 0) ≤ 1 := by
  classical
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast Finset.card_le_one.mpr (fun x hx y hy =>
    h x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)

theorem overlapG_nonneg [Fintype (Tuple Z)] (T : SolvedTable X A Z Last)
    (x y : X) (a c : A) : 0 ≤ overlapG T x y a c := by
  classical
  unfold overlapG
  rw [uniformProb_eq_card]
  positivity

theorem overlapG_row_sum_le [Fintype A] [DecidableEq A] [Fintype (Tuple Z)] [Nonempty (Tuple Z)]
    (T : SolvedTable X A Z Last) (x y : X) (a : A) :
    (∑ c, overlapG T x y a c) ≤ 1 := by
  classical
  unfold overlapG uniformProb
  rw [←uniformMean_sum,←uniformMean_const (Ω:=Tuple Z) 1]
  apply uniformMean_mono
  intro z
  simp only [uniformMean_const]
  apply sum_indicator_le_one
  intro c c' hc hc'
  exact T.injective_target y z (hc.symm.trans hc')

theorem overlapG_col_sum_le [Fintype A] [DecidableEq A] [Fintype (Tuple Z)] [Nonempty (Tuple Z)]
    (T : SolvedTable X A Z Last) (x y : X) (c : A) :
    (∑ a, overlapG T x y a c) ≤ 1 := by
  classical
  unfold overlapG uniformProb
  rw [←uniformMean_sum,←uniformMean_const (Ω:=Tuple Z) 1]
  apply uniformMean_mono
  intro z
  simp only [uniformMean_const]
  apply sum_indicator_le_one
  intro a a' ha ha'
  exact T.injective_target x z (ha.trans ha'.symm)

theorem overlapG_over_rows_le [Fintype X] [DecidableEq X] [Fintype (Tuple Z)] [Nonempty (Tuple Z)]
    (T : SolvedTable X A Z Last) (x : X) (a c : A) :
    (∑ y, overlapG T x y a c) ≤ 1 := by
  classical
  unfold overlapG uniformProb
  rw [←uniformMean_sum,←uniformMean_const (Ω:=Tuple Z) 1]
  apply uniformMean_mono
  intro z
  simp only [uniformMean_const]
  apply sum_indicator_le_one
  intro y y' hy hy'
  exact T.injective_row c z (hy.symm.trans hy')

theorem overlapTotal_le [Fintype A] [DecidableEq A] [Fintype (Tuple Z)] [Nonempty (Tuple Z)]
    (T : SolvedTable X A Z Last) (x y : X) :
    overlapTotal T x y ≤ Fintype.card A := by
  unfold overlapTotal
  calc
    _ ≤ ∑ _a : A, (1:ℝ) := Finset.sum_le_sum (fun a _ => overlapG_row_sum_le T x y a)
    _ = _ := by simp

theorem overlapG_distinct_same_symbol [Fintype (Tuple Z)] (T : SolvedTable X A Z Last)
    {x y : X} (hxy : x ≠ y) (a : A) : overlapG T x y a a = 0 := by
  classical
  unfold overlapG uniformProb uniformMean
  have h (z : Tuple Z) : T.F x a z ≠ T.F y a z := fun he => hxy (T.injective_row a z he)
  simp [h]

/-- Exact number of intersecting row outputs equals the number of equal-output
symbol pairs at this fixed common intermediate tuple. -/
theorem overlapAt_eq_sum [Fintype A] [DecidableEq Last] (T : SolvedTable X A Z Last)
    (x y : X) (z : Tuple Z) :
    ((rowOutputs T x z ∩ rowOutputs T y z).card : ℝ) =
      ∑ a : A, ∑ c : A, if T.F x a z = T.F y c z then (1:ℝ) else 0 := by
  classical
  let Q := (Finset.univ : Finset (A×A)).filter (fun p => T.F x p.1 z = T.F y p.2 z)
  have he : Q.image (fun p => T.F x p.1 z) = rowOutputs T x z ∩ rowOutputs T y z := by
    ext l
    simp only [Q,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter,rowOutputs]
    constructor
    · rintro ⟨⟨a,c⟩,h,he⟩
      exact ⟨⟨a,he⟩,⟨c,h.symm.trans he⟩⟩
    · rintro ⟨⟨a,ha⟩,⟨c,hc⟩⟩
      exact ⟨(a,c),ha.trans hc.symm,ha⟩
  have hi : Set.InjOn (fun p : A×A => T.F x p.1 z) Q := by
    intro p hp q hq hh
    have h₁ := T.injective_target x z hh
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    have h₂ := T.injective_target y z (hp'.symm.trans (hh.trans hq'))
    exact Prod.ext h₁ h₂
  rw [←he,Finset.card_image_of_injOn hi]
  rw [←Finset.sum_product (Finset.univ : Finset A) (Finset.univ : Finset A) (fun p => if T.F x p.1 z = T.F y p.2 z then (1:ℝ) else 0),Finset.univ_product_univ,←Finset.sum_filter]
  simp [Q]

theorem overlapTotal_eq_inter_expectation [Fintype A] [DecidableEq Last] [Fintype (Tuple Z)]
    (T : SolvedTable X A Z Last) (x y : X) :
    overlapTotal T x y = uniformMean (fun z =>
      ((rowOutputs T x z ∩ rowOutputs T y z).card : ℝ)) := by
  classical
  simp only [overlapAt_eq_sum,uniformMean_sum,overlapTotal,overlapG,uniformProb]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  unfold uniformMean
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : T.F x a z = T.F y c z <;> simp [h]

theorem commonRow_choose_intermediate [Fintype A] [DecidableEq Last]
    [Fintype (Tuple Z)] [Nonempty (Tuple Z)] [DecidableEq X]
    (T : SolvedTable X A Z Last) (x : X) (neighbors : Finset X)
    (H : ℝ) (_hH : 0 ≤ H) (hG : ∀ y ∈ neighbors, H < overlapTotal T x y) :
    ∃ z : Tuple Z, (neighbors.card : ℝ)*H ≤ ∑ y ∈ neighbors,
      ((rowOutputs T x z ∩ rowOutputs T y z).card : ℝ) := by
  classical
  let f (z : Tuple Z) := ∑ y ∈ neighbors, ((rowOutputs T x z ∩ rowOutputs T y z).card : ℝ)
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image (Finset.univ : Finset (Tuple Z)) f Finset.univ_nonempty
  have hmean : uniformMean f ≤ f z := by
    calc
      _ ≤ uniformMean (fun _ : Tuple Z => f z) := uniformMean_mono fun t => hz t (Finset.mem_univ _)
      _ = _ := uniformMean_const _
  have he : uniformMean f = ∑ y ∈ neighbors, overlapTotal T x y := by
    unfold f uniformMean
    rw [Finset.sum_comm,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro y _
    exact (overlapTotal_eq_inter_expectation T x y).symm
  have hle : (neighbors.card : ℝ)*H ≤ ∑ y ∈ neighbors, overlapTotal T x y := by
    simpa using (Finset.sum_le_sum (s:=neighbors) (f:=fun _ => H) (g:=overlapTotal T x)
      (fun y hy => (hG y hy).le))
  exact ⟨z,hle.trans (he ▸ hmean)⟩

/-- At least SH/(2r) of the actual neighbors have intersection at least H/2,
by the source's elementary truncation argument. -/
theorem commonRow_many_good [Fintype A] [Nonempty A] [DecidableEq Last] [DecidableEq X]
    (T : SolvedTable X A Z Last) (x : X) (z : Tuple Z) (neighbors : Finset X) (H : ℝ)
    (hH : 0 ≤ H)
    (hsum : (neighbors.card : ℝ)*H ≤ ∑ y ∈ neighbors,
      ((rowOutputs T x z ∩ rowOutputs T y z).card : ℝ)) :
    (neighbors.card : ℝ)*H / (2*Fintype.card A) ≤
      ((neighbors.filter fun y => H/2 ≤ ((rowOutputs T x z ∩ rowOutputs T y z).card : ℝ)).card : ℝ) := by
  classical
  let f (y : X) := ((rowOutputs T x z ∩ rowOutputs T y z).card : ℝ)
  let good := neighbors.filter fun y => H/2 ≤ f y
  have hle : ∀ y, f y ≤ Fintype.card A := by
    intro y
    unfold f
    rw [←card_rowOutputs T x z]
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have hsplit := Finset.sum_filter_add_sum_filter_not neighbors (fun y => H/2 ≤ f y) f
  have hg : ∑ y ∈ good, f y ≤ (good.card : ℝ)*Fintype.card A := by
    simpa using (Finset.sum_le_sum (s:=good) (f:=f) (g:=fun _ => (Fintype.card A : ℝ))
      (fun y _ => hle y))
  let bad := neighbors.filter fun y => ¬ H/2 ≤ f y
  have hb : ∑ y ∈ bad, f y ≤ (bad.card : ℝ)*(H/2) := by
    simpa using (Finset.sum_le_sum (s:=bad) (f:=f) (g:=fun _ => H/2)
      (fun y hy => (lt_of_not_ge (Finset.mem_filter.mp hy).2).le))
  have hc : (bad.card : ℝ) ≤ neighbors.card := by exact_mod_cast Finset.card_filter_le neighbors _
  have hcb := mul_le_mul_of_nonneg_right hc (show 0 ≤ H/2 by linarith)
  have hp : 0 < 2*(Fintype.card A : ℝ) := by exact_mod_cast Nat.mul_pos (by decide : 0<2) Fintype.card_pos
  change (neighbors.card : ℝ)*H / (2*Fintype.card A) ≤ (good.card : ℝ)
  apply (div_le_iff₀ hp).mpr
  change ∑ y ∈ good, f y + ∑ y ∈ bad, f y = ∑ y ∈ neighbors, f y at hsplit
  change (neighbors.card : ℝ)*H ≤ ∑ y ∈ neighbors, f y at hsum
  linarith

end SharpSparseBases
