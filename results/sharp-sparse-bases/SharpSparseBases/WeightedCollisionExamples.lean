module
public import SharpSparseBases.SolvedGridBridge

/-! Actual uniform distributions for the robust weighted relation
corollaries: deleting a fixed fraction of a solved fiber and bounded
numbers of completions of every deleted-coordinate projection. -/
@[expose] public section
open Filter Topology Real
open scoped BigOperators
namespace SharpSparseBases

universe u
variable {h : ℕ} {T : Type u} [DecidableEq T] {P : Fin h→Type u}
   [∀ i,DecidableEq (P i)]

/-- Uniform sampling from the actual retained requests. -/
noncomputable def uniformRequestMass (E : Finset T) (x : T) : ℝ :=
  if x∈E then 1/(E.card:ℝ) else 0

theorem uniformRequestMass_valid (E : Finset T) (hE : E.Nonempty) :
    RequestMass E (uniformRequestMass E) := by
  have hc : 0<(E.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hE
  refine ⟨fun x=>by unfold uniformRequestMass; split <;> positivity,?_⟩
  calc
    ∑ x∈E,uniformRequestMass E x=∑ _x∈E,1/(E.card:ℝ) :=
      Finset.sum_congr rfl fun x hx=>by simp [uniformRequestMass,hx]
    _=1 := by simp [hc.ne']

/-- The literal collision probability of two uniform draws is bounded by
maximum fibre cardinality divided by the request cardinality. -/
theorem uniformRequest_bounded_collision (proj : ∀ i,T→P i) (E : Finset T)
    (hE : E.Nonempty) (C : ℕ)
    (hC : ∀ i p,(E.filter (fun x=>proj i x=p)).card≤C) :
    ∀ i,collisionProbability proj E (uniformRequestMass E) i≤(C:ℝ)/E.card := by
  classical
  have hc : 0<(E.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hE
  intro i
  unfold collisionProbability
  have hinner (x : T) (hx : x∈E) :
      ∑ y∈E.filter (fun y=>proj i x=proj i y),uniformRequestMass E x*uniformRequestMass E y =
      ((E.filter (fun y=>proj i x=proj i y)).card:ℝ)*(1/(E.card:ℝ))^2 := by
    calc
      _ = ∑ _y∈E.filter (fun y=>proj i x=proj i y),(1/(E.card:ℝ))^2 := by
        apply Finset.sum_congr rfl
        intro y hy
        simp [uniformRequestMass,hx,(Finset.mem_filter.mp hy).1,pow_two]
      _ = _ := by simp
  calc
    _ ≤ ∑ _x∈E,(C:ℝ)*(1/(E.card:ℝ))^2 := by
      apply Finset.sum_le_sum
      intro x hx
      rw [hinner x hx]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have he : E.filter (fun y=>proj i x=proj i y)=E.filter (fun y=>proj i y=proj i x) := by
        ext y; simp [eq_comm]
      rw [he]
      exact_mod_cast hC i (proj i x)
    _ = _ := by simp; field_simp [hc.ne']

/-- Bounded completion count on a positive fraction of V words gives the
literal Δ/V collision bound, with a legal Δ=max(1,C/c). -/
theorem bounded_completion_collision (proj : ∀ i,T→P i) (E : Finset T)
    (V c : ℝ) (hV : 0<V) (hc : 0<c) (hsize : c*V≤E.card) (C : ℕ)
    (hC : ∀ i p,(E.filter (fun x=>proj i x=p)).card≤C) :
    ∃ μ : T→ℝ,RequestMass E μ ∧
      ∀ i,collisionProbability proj E μ i≤max 1 ((C:ℝ)/c)/V := by
  have hpos : 0<(E.card:ℝ) := (mul_pos hc hV).trans_le hsize
  have hne : E.Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
  refine ⟨uniformRequestMass E,uniformRequestMass_valid E hne,fun i=>?_⟩
  calc
    _ ≤ (C:ℝ)/E.card := uniformRequest_bounded_collision proj E hne C hC i
    _ ≤ (C:ℝ)/(c*V) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hc hV) hsize
    _ = ((C:ℝ)/c)/V := by rw [div_div]
    _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) hV.le

/-- Actual fixed-fraction surviving cells of a solved table: uniform law
retains collision bound 1/(cV), with c≤1. -/
theorem solved_grid_deleted_collision {d : ℕ} {X A Y : Type u} {Z : Fin d→Type u}
    [Fintype X] [∀ i,Fintype (Z i)] [DecidableEq X] [DecidableEq Y] [∀ i,DecidableEq (Z i)]
    [Nonempty X] [∀ i,Nonempty (Z i)]
    (S : SolvedTable X A Z Y) (a : A) (E : Finset (GridCell X Y Z))
    (hsub : E⊆solvedGrid S a) (c : ℝ) (hc : 0<c)
    (hsize : c*((Fintype.card X:ℝ)*∏ j,Fintype.card (Z j))≤E.card) :
    ∃ μ : GridCell X Y Z→ℝ,RequestMass E μ ∧
      ∀ i,collisionProbability (fun j=>gridDelete (X:=X) (Y:=Y) (Z:=Z) j) E μ i≤
        (1/c)/((Fintype.card X:ℝ)*∏ j,Fintype.card (Z j)) := by
  classical
  let V : ℝ := (Fintype.card X:ℝ)*∏ j,Fintype.card (Z j)
  have hV : 0<V := by
    unfold V
    exact mul_pos (by exact_mod_cast Fintype.card_pos (α:=X))
      (by exact_mod_cast (Finset.prod_pos (s:=Finset.univ) fun i _=>Fintype.card_pos (α:=Z i)))
  have hpos : 0<(E.card:ℝ) := (mul_pos hc hV).trans_le hsize
  have hE : E.Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
  have hp := (solvedGrid_linePacking S a).mono hsub
  obtain ⟨μ,hμ,hcol⟩ := uniformLinePacking_collision _ E E (Finset.Subset.refl _) hp hE
  refine ⟨μ,hμ,fun i=>?_⟩
  change _≤(1/c)/V
  rw [hcol i,div_div]
  exact one_div_le_one_div_of_le (mul_pos hc hV) hsize

/-- Constant collision loss automatically satisfies the source sublog
spread requirement. -/
theorem constant_collision_loss_small (Δ : ℝ) (J : ℕ→ℝ)
    (hJ : Tendsto J atTop atTop) :
    Tendsto (fun n=>log Δ/J n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop hJ

/-- Literal full word family [N]^h, projected by deleting any of its
h coordinates. At least c*N^(h−1) words and at most C completions of
any h−1 letters give the source uniform collision loss. -/
theorem full_word_family_collision (h N : ℕ) (hN : 0<N)
    (E : Finset (Fin h→Fin N)) (c : ℝ) (hc : 0<c) (C : ℕ)
    (hsize : c*(N:ℝ)^(h-1)≤E.card)
    (hC : ∀ (i : Fin h) (p : {j : Fin h // j≠i}→Fin N),
      (E.filter (fun x=>deleteCoordinate (α:=fun _ : Fin h=>Fin N) i x=p)).card≤C) :
    ∃ μ : (Fin h→Fin N)→ℝ,RequestMass E μ ∧
      ∀ i,collisionProbability (fun j=>deleteCoordinate (α:=fun _ : Fin h=>Fin N) j) E μ i≤
        max 1 ((C:ℝ)/c)/(N:ℝ)^(h-1) := by
  classical
  exact bounded_completion_collision _ E _ c (by exact_mod_cast pow_pos hN (h-1)) hc hsize C hC

end SharpSparseBases
