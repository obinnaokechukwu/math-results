module
public import SharpSparseBases.IntegerCritical
public import SharpSparseBases.SolvedGridParameters
public import SharpSparseBases.WeightedUpper

/-! Actual unconditional integer applications. Bind the exact generic
weighted upper theorem to literal solved-table graphs and discharge the
last explicit upper-box premise in every integer consumer. -/
@[expose] public section
open Filter Topology Real
open scoped BigOperators
namespace SharpSparseBases
open WeightedAsymptotic

theorem solvedBoxUpperNonempty_actual (d : ℕ) : SolvedBoxUpperNonempty d := by
  classical
  intro N X A Z _ _ _ _ _ _ T hNpos hN hcard hx hz hu hus
  let m (n : ℕ) := Fintype.card (A n)
  have hm : ∀ᶠ n in atTop,0<m n := Eventually.of_forall fun n=>Fintype.card_pos
  apply solved_grid_upper_from_weighted N X A Z T hN hm hu hus
  intro W hW η hη
  let P := solvedFixedParameters d N m W
  let Amax : ℕ→ℝ := fun _=>(⌈((d+2:ℕ):ℝ)^2*1⌉₊:ℝ)
  let R (n : ℕ) : ℝ := Fintype.card (X n)
  let Q := solvedAxisCap N Z
  have H := sparse_range_lower (by omega : 2≤d+2) N m hN hm hu hus
  have hFixed : P.FixedRange Amax := solvedFixedParameters_range N m W 1 hW le_rfl H
  have hR : LogScale P.N R 1 := ⟨Eventually.of_forall fun n=>by
    change 0<(Fintype.card (X n):ℝ)
    exact_mod_cast Fintype.card_pos (α:=X n),hx⟩
  have hQ : LogScale P.N Q 0 := solvedAxisCap_scale N Z hN hz
  let E (n : ℕ) (a : A n) := solvedGrid (T n) a
  let μ (n : ℕ) (a : A n) := Classical.choose (solvedGrid_uniform_collision (T n) a)
  have hμ (n : ℕ) (a : A n) : RequestMass (E n a) (μ n a) :=
    (Classical.choose_spec (solvedGrid_uniform_collision (T n) a)).1
  have hcoll : ∀ᶠ n in atTop,∀ a i,collisionProbability
      (fun j=>gridDelete (X:=X n) (Y:=Fin (N n)) (Z:=Z n) j) (E n a) (μ n a) i≤
        1/((Fintype.card (X n):ℝ)*Fintype.card (GridTuple (Z n))) := by
    filter_upwards [] with n a i
    have h := (Classical.choose_spec (solvedGrid_uniform_collision (T n) a)).2 i
    change collisionProbability _ _ _ _≤_
    rw [h]
    simp [GridTuple,Fintype.card_pi,Nat.cast_mul]
  have hOut := P.weighted_cover_upper Amax R Q (fun _=>1) hFixed hR hQ N X A Z E μ
    (fun _=>rfl) (fun _=>rfl) (fun _=>rfl)
    (Eventually.of_forall fun n=>by change (Fintype.card (X n):ℝ)≤(N n:ℝ); exact_mod_cast (hcard n).1)
    (Eventually.of_forall fun n=>solvedAxisCap_bound N Z n (hNpos n) (hcard n).2)
    (Eventually.of_forall fun _=>⟨le_rfl,le_rfl⟩) hμ hcoll η hη
  filter_upwards [hOut] with n hn
  obtain ⟨B,hcov,hcost⟩ := hn
  refine ⟨B,hcov,?_⟩
  have hPi : P.Pi n=W^(d+1) := by simp [P,solvedFixedParameters,Parameters.Pi]
  unfold Parameters.J Parameters.L at hcost
  rw [hPi] at hcost
  exact hcost

/-- The manuscript's generic restricted solved-table theorem, with its
small nonrow sides and actual eventual sparse range. -/
theorem solvedBoxUpper_actual (d : ℕ) : SolvedBoxUpper d :=
  solvedBoxUpper_of_nonempty (solvedBoxUpperNonempty_actual d)

/-- Exact finite prime application; no asymptotic box theorem premise. -/
theorem prime_application {e : ℕ} (N : ℕ→ℕ) (A : ℕ→Finset ℕ)
    (hN : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop)
    (hA : ∀ᶠ n in atTop,∀ a∈A n,2*(e+1)≤a ∧ a≤N n)
    (hm : ∀ᶠ n in atTop,0<(A n).card)
    (hu : Tendsto (fun n ↦ primeSparseU (e+2) (N n) (A n).card) atTop atTop)
    (hus : Tendsto (fun n ↦ primeSparseU (e+2) (N n) (A n).card/log (N n:ℝ)) atTop (𝓝 0)) :
    ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ P D : Finset ℕ,
      (∀ p∈P,p.Prime) ∧ PrimeShiftCovers (e+1) (↑(A n)) (↑P) (↑D) ∧
      ((P.card:ℝ)+D.card)≤(1+δ)*sparseScale (e+2) (N n) (A n).card ∧
      (D.card:ℝ)≤δ*sparseScale (e+2) (N n) (A n).card :=
  prime_application_consumer (solvedBoxUpper_actual e) N A hN hA hm hu hus

/-- The full printed envelope equivalence, both directions unconditional. -/
theorem thin_envelope_iff {e : ℕ} (f : ℕ→ℝ) (hf : Monotone f) (hf0 : ∀ n,0≤f n) :
    EnvelopeLittleO f (fun n ↦ rootScale (e+2) n*log n) ↔
    ∀ A : Set ℕ, (∀ a∈A,0<a) → (∀ n,(countUpTo A n:ℝ)≤f n) →
      ∃ B : Set ℕ, NatBasisCovers (e+2) A B ∧ CountLittleO B (rootScale (e+2)) :=
  thin_envelope_iff_consumer (solvedBoxUpper_actual e) f hf hf0

/-- Actual infinite thin basis with h−1 primes in every sufficiently
large target's representation. -/
theorem thin_envelope_sufficient {e : ℕ}
    (f : ℕ→ℝ) (hf : EnvelopeLittleO f (fun n ↦ rootScale (e+2) n*log n))
    (A : Set ℕ) (hApos : ∀ a∈A,0<a) (hAf : ∀ n,(countUpTo A n:ℝ)≤f n) :
    ∃ B : Set ℕ, NatBasisCovers (e+2) A B ∧ CountLittleO B (rootScale (e+2)) ∧
      ∃ K : ℕ,∀ a∈A,K<a → ∃ t : Fin (e+1)→ℕ,(∀ i,(t i).Prime ∧ t i∈B) ∧
        ∃ y∈B,(∑ i,t i)+y=a :=
  thin_envelope_sufficient_consumer (solvedBoxUpper_actual e) f hf A hApos hAf

/-- Actual critical integer maximum-minimum leading constant 4, both
directions on the same [1,N] domain, with unrestricted signed summands. -/
theorem critical_integer_constant :
    ∀ δ : ℝ,0<δ → ∀ᶠ N : ℕ in atTop,
      (∀ A : Finset ℕ, (∀ a∈A,1≤a ∧ a≤N) → A.card=criticalTargets 2 N →
        ∃ B : Finset ℤ,IntBasisCovers 2 (↑(A.image Int.ofNat)) (↑B) ∧
          (B.card:ℝ)≤(4+δ)*criticalIntegerScale N) ∧
      (∃ A : Finset ℤ,A.card=criticalTargets 2 N ∧ (∀ a∈A,1≤a ∧ a≤(N:ℤ)) ∧
        ∀ B : Finset ℤ,IntBasisCovers 2 (↑A) (↑B) →
          (4-δ)*criticalIntegerScale N<(B.card:ℝ)) :=
  fun δ hδ=>(critical_integer_upper_uniform (solvedBoxUpper_actual 0) δ hδ).and
    (critical_integer_lower_uniform δ hδ)

/-- Almost all actual m-subsets of the integer interval [2(h−1),N]
cannot have an unrestricted signed integer basis of cost below
the source (1−ε) sparse value. -/
theorem prime_application_typical_lower {e : ℕ} {ε : ℝ} (he0 : 0<ε) (he1 : ε<1)
    (N m : ℕ→ℕ)
    (hN : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop)
    (hm : ∀ᶠ n in atTop,0<m n)
    (hu : Tendsto (fun n ↦ primeSparseU (e+2) (N n) (m n)) atTop atTop)
    (hus : Tendsto (fun n ↦ primeSparseU (e+2) (N n) (m n)/log (N n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ uniformProbability (Fin (N n-2*(e+1)+1)) (m n)
      (fun S ↦ ∃ B : Finset ℤ,
        (B.card:ℝ)≤(1-ε)*sparseScale (e+2) (N n) (m n) ∧
        IntBasisCovers (e+2) (↑(windowIntegers (2*(e+1)) (N n-2*(e+1)+1) S)) (↑B)))
      atTop (𝓝 0) := by
  classical
  have H := sparse_range_lower (by omega : 2≤e+2) N m hN hm hu hus
  apply (integer_window_probability_tendsto_zero (h:=e+2) (base:=2*(e+1)) (by omega) (by omega)
    he0 he1 N m H).congr'
  filter_upwards [hN.eventually_gt_atTop 1,hm,hu.eventually_gt_atTop 0] with n hn hm' hu'
  have he : lowerRawBudget (e+2) ε (N n) (m n) 1=(1-ε)*sparseScale (e+2) (N n) (m n) := by
    unfold lowerRawBudget lowerCoeff sparseScale
    rw [sparseU_lowerJ (by omega) (by exact_mod_cast hn) hm']
    ring
  have hp : 0≤(1-ε)*sparseScale (e+2) (N n) (m n) := by
    unfold sparseScale
    apply mul_nonneg (by linarith)
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) hu'.le
    · exact (log_pos hn).le
  congr 1
  funext S
  apply propext
  constructor
  · rintro ⟨B,hB,hcov⟩
    refine ⟨B,?_,hcov⟩
    exact (show (B.card:ℝ)≤lowerBudget (e+2) ε (N n) (m n) 1 by exact_mod_cast hB).trans (by
      unfold lowerBudget; rw [he]; exact Nat.floor_le hp)
  · rintro ⟨B,hB,hcov⟩
    refine ⟨B,?_,hcov⟩
    unfold lowerBudget
    rw [he]
    exact (Nat.le_floor_iff hp).mpr hB

end SharpSparseBases
