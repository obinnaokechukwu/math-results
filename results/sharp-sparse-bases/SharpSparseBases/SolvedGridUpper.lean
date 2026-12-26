module
public import SharpSparseBases.SolvedGridBridge
public import SharpSparseBases.WeightedCoverAssembly

/-! Fixed-weight actual grid cover converts to the source small-side
solved-box guarantee. This is the direct consumer of the eventual
weighted relation theorem, not an assumption in the final endpoint. -/
@[expose] public section
open Filter Topology Real
open scoped BigOperators
namespace SharpSparseBases

theorem gridBox_solved_cover {d : ℕ} {X A Y : Type} {Z : Fin d→Type}
    [Fintype X] [Fintype A] [∀ i,Fintype (Z i)]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [∀ i,DecidableEq (Z i)]
    (T : SolvedTable X A Z Y) (B : GridBox X Y Z) :
    B.covers (solvedGrid T) Finset.univ ↔
      ∀ a : A,∃ x∈B.rows,∃ z : Tuple Z,(∀ i,z i∈B.middle i) ∧ T.F x a z∈B.last := by
  constructor
  · intro h a
    obtain ⟨⟨x,z,y⟩,hp,hm⟩ := h a (Finset.mem_univ _)
    exact ⟨x,hm.1,z,hm.2.1,(mem_solvedGrid _ _ _ _ _).mp hp ▸ hm.2.2⟩
  · intro h a _
    obtain ⟨x,hx,z,hz,hy⟩ := h a
    exact ⟨(x,z,T.F x a z),(mem_solvedGrid _ _ _ _ _).mpr rfl,hx,hz,hy⟩

/-- Exact fixed-weight consequence, with the actual output GridBox. -/
theorem solved_grid_upper_from_weighted {d : ℕ}
    (N : ℕ→ℕ) (X A : ℕ→Type) (Z : ℕ→Fin d→Type)
    [∀ n,Fintype (X n)] [∀ n,Fintype (A n)] [∀ n i,Fintype (Z n i)]
    [∀ n,DecidableEq (X n)] [∀ n,DecidableEq (A n)] [∀ n i,DecidableEq (Z n i)]
    (T : ∀ n,SolvedTable (X n) (A n) (Z n) (Fin (N n)))
    (hN : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop)
    (hm : ∀ᶠ n in atTop,0<Fintype.card (A n))
    (hu : Tendsto (fun n ↦ primeSparseU (d+2) (N n) (Fintype.card (A n))) atTop atTop)
    (hus : Tendsto (fun n ↦ primeSparseU (d+2) (N n) (Fintype.card (A n))/log (N n:ℝ)) atTop (𝓝 0))
    (hweighted : ∀ W : ℝ,1≤W → ∀ η : ℝ,0<η → ∀ᶠ n in atTop,
      ∃ B : GridBox (X n) (Fin (N n)) (Z n), B.covers (solvedGrid (T n)) Finset.univ ∧
        B.cost (fun _=>W)≤(1+η)*((d+2:ℕ):ℝ)/(d+1:ℕ)*(Fintype.card (A n):ℝ)*
          lowerJ (d+2) (N n) (Fintype.card (A n)) (W^(d+1))/log (N n:ℝ)) :
    ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ (R : Finset (X n)) (B : Box (Z n)) (Y : Finset (Fin (N n))),
      (∀ a : A n,∃ x∈R,∃ z : Tuple (Z n), (∀ i,z i∈B i) ∧ (T n).F x a z∈Y) ∧
      ((R.card:ℝ)+(∑ i,((B i).card:ℝ))+Y.card)≤(1+δ)*sparseScale (d+2) (N n) (Fintype.card (A n)) ∧
      ((∑ i,((B i).card:ℝ))+Y.card)≤δ*sparseScale (d+2) (N n) (Fintype.card (A n)) := by
  let m (n : ℕ) := Fintype.card (A n)
  let V (n : ℕ) := sparseScale (d+2) (N n) (m n)
  have H := sparse_range_lower (by omega : 2≤d+2) N m hN hm hu hus
  intro δ hδ
  let η := min (δ/4) (1/4)
  have hη : 0<η := by unfold η; positivity
  let W := max 1 ((1+δ)/δ)
  have hW : 1≤W := le_max_left _ _
  have hWδ : 1+δ≤δ*W := by
    have h := (div_le_iff₀ hδ).mp (le_max_right (1:ℝ) ((1+δ)/δ))
    nlinarith
  let Q (n : ℕ) := ((d+2:ℕ):ℝ)/(d+1:ℕ)*(m n:ℝ)*
      lowerJ (d+2) (N n) (m n) (W^(d+1))/log (N n:ℝ)
  have hratio : Tendsto (fun n=>Q n/V n) atTop (𝓝 1) := by
    simpa [Q,V,sparseScale_eq_sparseValue, Nat.add_sub_cancel] using
      fixed_weight_price_ratio (h:=d+2) (by omega) (fun n=>(N n:ℝ)) (fun n=>(m n:ℝ)) H W hW
  have hVat : Tendsto V atTop atTop := by
    simpa [V,sparseScale_eq_sparseValue] using sparseValue_atTop (by omega : 2≤d+2) (fun n=>(N n:ℝ)) (fun n=>(m n:ℝ)) H
  filter_upwards [hweighted W hW η hη,hratio.eventually (gt_mem_nhds (show (1:ℝ)<1+η by linarith)),
    hVat.eventually_gt_atTop 0] with n hn hratio hnV
  obtain ⟨B,hB,hc⟩ := hn
  have hQ : Q n≤(1+η)*V n := (div_le_iff₀ hnV).mp hratio.le
  have hcost : B.cost (fun _=>W)≤(1+δ)*V n := by
    have hη1 : η≤1/4 := min_le_right _ _
    have hηδ : η≤δ/4 := min_le_left _ _
    have he : (1+η)^2≤1+δ := by nlinarith [mul_nonneg hη.le (show 0≤1/4-η by linarith)]
    have hc' : B.cost (fun _=>W)≤(1+η)*Q n := by
      apply hc.trans_eq
      unfold Q m
      ring
    exact hc'.trans ((mul_le_mul_of_nonneg_left hQ (by positivity)).trans (by
      rw [←mul_assoc,←pow_two]
      exact mul_le_mul_of_nonneg_right he hnV.le))
  let other : ℝ := (∑ i,((B.middle i).card:ℝ))+B.last.card
  have hOther : 0≤other := by unfold other; positivity
  have hrow : 0≤(B.rows.card:ℝ) := Nat.cast_nonneg _
  have hsplit : B.cost (fun _=>W)=(B.rows.card:ℝ)+W*other := by
    unfold GridBox.cost other
    rw [mul_add,Finset.mul_sum]
    ring
  rw [hsplit] at hcost
  have hother : other≤δ*V n := by
    have hWo : W*other≤(1+δ)*V n := by linarith
    have hWt := mul_le_mul_of_nonneg_right hWδ hnV.le
    exact le_of_mul_le_mul_left (hWo.trans (by simpa [mul_assoc,mul_comm,mul_left_comm] using hWt)) (show 0<W by linarith)
  refine ⟨B.rows,B.middle,B.last,(gridBox_solved_cover _ _).mp hB,?_,hother⟩
  have hWother := mul_le_mul_of_nonneg_right hW hOther
  have ht : (B.rows.card:ℝ)+other≤(1+δ)*V n := by nlinarith
  simpa [other,V,m,add_assoc] using ht

end SharpSparseBases
