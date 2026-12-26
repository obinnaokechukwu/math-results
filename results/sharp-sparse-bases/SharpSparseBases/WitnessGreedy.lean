module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-! # Finite greedy row selection and marked moments -/
public section
namespace SharpSparseBases
open scoped BigOperators
universe u v w z

/-- Uniform expectation on the finite sample space. -/
noncomputable def uniformMean {Ω : Type u} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω, f ω) / Fintype.card Ω

/-- Actual set of symbols covered by the selected rows. -/
def coveredRows {X : Type u} {A : Type v} [DecidableEq A] (cover : X → Finset A)
    (rows : Finset X) : Finset A := rows.biUnion cover

theorem greedyRows {X : Type u} {A : Type v} [Fintype X] [DecidableEq X]
    [DecidableEq A] (cover : X → Finset A) (t : ℝ) (ht : 0 < t) :
    ∃ rows : Finset X, (rows.card : ℝ) * t ≤ (coveredRows cover rows).card ∧
      ∀ x, ((cover x \ coveredRows cover rows).card : ℝ) < t := by
  classical
  let candidates := (Finset.univ : Finset X).powerset.filter
    (fun s => (s.card : ℝ) * t ≤ (coveredRows cover s).card)
  have hc : candidates.Nonempty := ⟨∅, by simp [candidates,coveredRows]⟩
  obtain ⟨rows, hr, hmax⟩ := Finset.exists_max_image candidates
    (fun s => (coveredRows cover s).card) hc
  have hcost := (Finset.mem_filter.mp hr).2
  refine ⟨rows,hcost,?_⟩
  intro x
  by_contra! hlarge
  have hx : x ∉ rows := by
    intro hx
    have hsub : cover x ⊆ coveredRows cover rows := by
      intro a ha
      exact Finset.mem_biUnion.mpr ⟨x,hx,ha⟩
    have he : cover x \ coveredRows cover rows = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hsub
    rw [he,Finset.card_empty,Nat.cast_zero] at hlarge
    linarith
  have hcov : coveredRows cover (insert x rows) = cover x ∪ coveredRows cover rows := by
    simp [coveredRows,Finset.biUnion_insert]
  have hcard : (coveredRows cover (insert x rows)).card =
      (cover x \ coveredRows cover rows).card + (coveredRows cover rows).card := by
    rw [hcov]
    have h₁ := Finset.card_union_add_card_inter (cover x) (coveredRows cover rows)
    have h₂ := Finset.card_sdiff_add_card_inter (cover x) (coveredRows cover rows)
    omega
  have hnew : insert x rows ∈ candidates := by
    simp only [candidates,Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and]
    rw [Finset.card_insert_of_notMem hx,hcard]
    push_cast
    nlinarith
  have hh := hmax (insert x rows) hnew
  rw [hcard] at hh
  have hpos : 0 < (cover x \ coveredRows cover rows).card := by
    by_contra! hn
    have he : (cover x \ coveredRows cover rows).card = 0 := by omega
    rw [he,Nat.cast_zero] at hlarge
    linarith
  omega

/-- Number of actual successful witnesses containing the distinguished symbol. -/
noncomputable def markedWitnessCount {W : Type u} {A : Type v} [DecidableEq A]
    (success : Finset W) (target : W → Finset A) (a : A) : ℝ :=
  ((success.filter fun w => a ∈ target w).card : ℝ)

theorem markedWitnessCount_eq_sum {W : Type u} {A : Type v} [DecidableEq A]
    (success : Finset W) (target : W → Finset A) (a : A) :
    markedWitnessCount success target a = ∑ w ∈ success, if a ∈ target w then 1 else 0 := by
  classical
  simp [markedWitnessCount]

/-- At termination every successful k-witness has at least δk symbols
in the actual covered set U, hence the total marked mass inequality. -/
theorem greedy_marked_mass {X : Type u} {A : Type v} {W : Type w}
    [Fintype A] [DecidableEq A] (cover : X → Finset A) (row : W → X)
    (target : W → Finset A) (success : Finset W) (U : Finset A) (k : ℕ) (δ : ℝ)
    (hcard : ∀ w ∈ success, (target w).card = k)
    (hsub : ∀ w ∈ success, target w ⊆ cover (row w))
    (hstop : ∀ x, ((cover x \ U).card : ℝ) < (1-δ)*k) :
    δ * (∑ a : A, markedWitnessCount success target a) ≤
      ∑ a ∈ U, markedWitnessCount success target a := by
  classical
  simp only [markedWitnessCount_eq_sum]
  rw [Finset.sum_comm,Finset.sum_comm (s := U)]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w hw
  have hs : target w \ U ⊆ cover (row w) \ U := Finset.sdiff_subset_sdiff (hsub w hw) (by rfl)
  have hh := hstop (row w)
  have hle : ((target w \ U).card : ℝ) ≤ (cover (row w) \ U).card := by exact_mod_cast Finset.card_le_card hs
  have hsplit : (target w \ U).card + (target w ∩ U).card = (target w).card :=
    Finset.card_sdiff_add_card_inter _ _
  have hleft : (∑ a : A, if a ∈ target w then (1:ℝ) else 0) = (target w).card := by
    rw [← Finset.sum_filter]; simp
  have hright : (∑ a ∈ U, if a ∈ target w then (1:ℝ) else 0) = (target w ∩ U).card := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have he : U.filter (fun a => a ∈ target w) = target w ∩ U := by
      ext a
      simp [and_comm]
    rw [he]
  rw [hleft,hright,hcard w hw]
  have hsplit' : ((target w \ U).card : ℝ) + (target w ∩ U).card = k := by
    exact_mod_cast hsplit.trans (hcard w hw)
  linarith

/-- Finite sample-symbol Cauchy--Schwarz, with literal set membership. -/
theorem marked_mass_cauchy {Ω : Type u} {A : Type v} [Fintype Ω] [Fintype A]
    [DecidableEq A] (U : Ω → Finset A) (Z : Ω → A → ℝ) :
    (∑ ω, ∑ a ∈ U ω, Z ω a)^2 ≤
      (∑ ω, ((U ω).card : ℝ)) * (∑ ω, ∑ a, (Z ω a)^2) := by
  classical
  let f : Ω × A → ℝ := fun p => if p.2 ∈ U p.1 then 1 else 0
  let g : Ω × A → ℝ := fun p => Z p.1 p.2
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Ω × A)) f g
  simp only [← Finset.univ_product_univ,Finset.sum_product,f,g,ite_mul,one_mul,zero_mul,
    ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0)] at h
  have h₁ (ω : Ω) : (∑ a : A, if a ∈ U ω then (1:ℝ) else 0) = (U ω).card := by
    rw [← Finset.sum_filter]; simp
  have h₂ (ω : Ω) : (∑ a : A, if a ∈ U ω then Z ω a else 0) = ∑ a ∈ U ω, Z ω a := by
    rw [← Finset.sum_filter]; simp
  simpa only [h₁,h₂] using h

/-- Averaging with an external total marked mass and squared-count cap.
This also applies to the weighted marked witness proof. -/
theorem exists_coverage_of_moment {Ω : Type u} {A : Type v} [Fintype Ω] [Nonempty Ω]
    [Fintype A] [DecidableEq A] (U : Ω → Finset A) (Z : Ω → A → ℝ) (J K : ℝ)
    (hJ : 0 ≤ J) (hK : 0 < K)
    (hmass : J ≤ uniformMean (fun ω => ∑ a ∈ U ω, Z ω a))
    (hsq : uniformMean (fun ω => ∑ a, (Z ω a)^2) ≤ K) :
    ∃ ω, J^2 / K ≤ ((U ω).card : ℝ) := by
  classical
  obtain ⟨ω,_,hω⟩ := Finset.exists_max_image (Finset.univ : Finset Ω)
    (fun ω => (U ω).card) Finset.univ_nonempty
  have hΩ : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hM : J * (Fintype.card Ω : ℝ) ≤ ∑ ω, ∑ a ∈ U ω, Z ω a :=
    (le_div_iff₀ hΩ).mp hmass
  have hS : (∑ ω, ∑ a, (Z ω a)^2) ≤ K * (Fintype.card Ω : ℝ) :=
    (div_le_iff₀ hΩ).mp hsq
  have hC : (∑ ω, ((U ω).card : ℝ)) ≤ (Fintype.card Ω : ℝ) * (U ω).card := by
    calc
      _ ≤ ∑ _x : Ω, ((U ω).card : ℝ) := Finset.sum_le_sum (fun x hx => by exact_mod_cast hω x hx)
      _ = _ := by simp
  have hC₀ : 0 ≤ ∑ ω, ((U ω).card : ℝ) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hS₀ : 0 ≤ ∑ ω, ∑ a, (Z ω a)^2 := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hJ₀ : 0 ≤ J * (Fintype.card Ω : ℝ) := mul_nonneg hJ hΩ.le
  have hh := (pow_le_pow_left₀ hJ₀ hM 2).trans (marked_mass_cauchy U Z)
  have hh' := hh.trans (mul_le_mul hC hS hS₀ (mul_nonneg hΩ.le (Nat.cast_nonneg _)))
  refine ⟨ω,(div_le_iff₀ hK).mpr ?_⟩
  have ht : (J^2) * (Fintype.card Ω : ℝ)^2 ≤
      (((U ω).card : ℝ) * K) * (Fintype.card Ω : ℝ)^2 := by
    nlinarith only [hh']
  exact le_of_mul_le_mul_right ht (sq_pos_of_pos hΩ)

/-- Greedy selection with actual witness counts and uniform marked means. -/
theorem greedy_selection {Ω : Type u} {X : Type v} {A : Type w} {W : Type z}
    [Fintype Ω] [Nonempty Ω] [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    (cover : Ω → X → Finset A) (row : W → X) (target : W → Finset A)
    (success : Ω → Finset W) (k : ℕ) (hk : 0 < k) (δ C μ : ℝ)
    (hδ : 0 < δ) (hδ' : δ < 1) (hC : 0 < C) (hμ : 0 < μ)
    (hr : 0 < Fintype.card A)
    (hcard : ∀ ω w, w ∈ success ω → (target w).card = k)
    (hsub : ∀ ω w, w ∈ success ω → target w ⊆ cover ω (row w))
    (hmean : ∀ a, uniformMean (fun ω => markedWitnessCount (success ω) target a) = μ)
    (hmoment : ∀ a, uniformMean (fun ω => (markedWitnessCount (success ω) target a)^2) ≤ C*μ^2) :
    ∃ (ω : Ω) (rows : Finset X),
      δ^2 * Fintype.card A / C ≤ ((coveredRows (cover ω) rows).card : ℝ) ∧
      (rows.card : ℝ) * ((1-δ)*k) ≤ (coveredRows (cover ω) rows).card := by
  classical
  have ht : 0 < (1-δ)*(k:ℝ) := mul_pos (sub_pos.mpr hδ') (by exact_mod_cast hk)
  choose rows hcost hstop using fun ω => greedyRows (cover ω) ((1-δ)*k) ht
  let U : Ω → Finset A := fun ω => coveredRows (cover ω) (rows ω)
  let Z : Ω → A → ℝ := fun ω a => markedWitnessCount (success ω) target a
  have hΩ : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hr' : 0 < (Fintype.card A : ℝ) := by exact_mod_cast hr
  have hmass₀ (ω : Ω) : δ * (∑ a, Z ω a) ≤ ∑ a ∈ U ω, Z ω a :=
    greedy_marked_mass (cover ω) row target (success ω) (U ω) k δ (hcard ω) (hsub ω) (hstop ω)
  have hmass : δ * (Fintype.card A : ℝ) * μ ≤ uniformMean (fun ω => ∑ a ∈ U ω, Z ω a) := by
    have hh := Finset.sum_le_sum (fun (ω : Ω) (_ : ω ∈ Finset.univ) => hmass₀ ω)
    rw [← Finset.mul_sum,Finset.sum_comm] at hh
    have hsum (a : A) : ∑ ω, Z ω a = μ * Fintype.card Ω := by
      exact (div_eq_iff hΩ.ne').mp (hmean a)
    simp only [hsum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
    apply (le_div_iff₀ hΩ).mpr
    nlinarith only [hh]
  have hsq : uniformMean (fun ω => ∑ a, (Z ω a)^2) ≤ Fintype.card A * (C*μ^2) := by
    unfold uniformMean
    rw [Finset.sum_comm,Finset.sum_div]
    calc
      _ ≤ ∑ _a : A, C*μ^2 := Finset.sum_le_sum fun a _ => hmoment a
      _ = _ := by simp
  have hJ : 0 ≤ δ * (Fintype.card A : ℝ) * μ := (mul_pos (mul_pos hδ hr') hμ).le
  have hK : 0 < (Fintype.card A : ℝ) * (C*μ^2) := mul_pos hr' (mul_pos hC (sq_pos_of_pos hμ))
  obtain ⟨ω,hω⟩ := exists_coverage_of_moment U Z _ _ hJ hK hmass hsq
  have hEq : (δ * (Fintype.card A : ℝ) * μ)^2 /
      ((Fintype.card A : ℝ) * (C*μ^2)) = δ^2 * Fintype.card A / C := by
    field_simp [hr'.ne',hμ.ne',hC.ne']
  rw [hEq] at hω
  exact ⟨ω,rows ω,hω,hcost ω⟩

end SharpSparseBases
