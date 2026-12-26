module
public import SharpSparseBases.UnweightedWitness
public import SharpSparseBases.UnweightedOverlap
import all SharpSparseBases.WitnessProbability
import all SharpSparseBases.WitnessGreedy
/-! # Actual marked second moment: summing ordinary and exceptional row pairs. -/
@[expose] public section
namespace SharpSparseBases
open Real
universe u
variable {X A Y : Type u} {d b k : ℕ} {Z : Fin d→Type u}
variable [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
variable [Fintype (Tuple Z)] [Nonempty (Tuple Z)]

noncomputable def markedLeftOverlap (T : SolvedTable X A Z Y) (x y : X) (a : A) : ℝ :=
  ∑ c∈Finset.univ.erase a, overlapG T x y a c

noncomputable def markedRightOverlap (T : SolvedTable X A Z Y) (x y : X) (a : A) : ℝ :=
  ∑ c∈Finset.univ.erase a, overlapG T x y c a

omit [Fintype X] [DecidableEq X] in
theorem markedLeft_right_bounds (T : SolvedTable X A Z Y) (x y : X) (a : A) :
    0≤markedLeftOverlap T x y a ∧ markedLeftOverlap T x y a≤1 ∧
      0≤markedRightOverlap T x y a ∧ markedRightOverlap T x y a≤1 := by
  classical
  refine ⟨Finset.sum_nonneg (fun _ _ => overlapG_nonneg T ..),?_,
    Finset.sum_nonneg (fun _ _ => overlapG_nonneg T ..),?_⟩
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => overlapG_nonneg T ..)).trans
      (overlapG_row_sum_le T x y a)
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => overlapG_nonneg T ..)).trans
      (overlapG_col_sum_le T x y a)

theorem markedLeft_right_sum (T : SolvedTable X A Z Y) (x : X) (a : A) :
    (∑ y,markedLeftOverlap T x y a)≤Fintype.card A ∧
      (∑ y,markedRightOverlap T x y a)≤Fintype.card A ∧
      (∑ y,markedLeftOverlap T x y a*markedRightOverlap T x y a)≤Fintype.card A := by
  classical
  have hl : (∑ y,markedLeftOverlap T x y a)≤Fintype.card A := by
    unfold markedLeftOverlap
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _c∈Finset.univ.erase a,(1:ℝ) := Finset.sum_le_sum (fun c _ => overlapG_over_rows_le T x a c)
      _ ≤ _ := by simp
  have hr : (∑ y,markedRightOverlap T x y a)≤Fintype.card A := by
    unfold markedRightOverlap
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _c∈Finset.univ.erase a,(1:ℝ) := Finset.sum_le_sum (fun c _ => overlapG_over_rows_le T x c a)
      _ ≤ _ := by simp
  refine ⟨hl,hr,?_⟩
  apply (Finset.sum_le_sum (fun y (_ : y∈Finset.univ) => ?_)).trans hl
  obtain ⟨hL,_,_,hR⟩ := markedLeft_right_bounds T x y a
  exact mul_le_of_le_one_right hL hR

/-- Formula (406), with all ordered row pairs included as a nonnegative
majorant. -/
theorem marked_row_product_sum (T : SolvedTable X A Z Y) (x : X) (a : A)
    (t : ℝ) (ht : 0≤t) :
    (∑ y,(1+t*markedLeftOverlap T x y a)*(1+t*markedRightOverlap T x y a))
      ≤(Fintype.card X:ℝ)+(Fintype.card A:ℝ)*(2*t+t^2) := by
  have ⟨hl,hr,hp⟩ := markedLeft_right_sum T x a
  have he : (∑ y,(1+t*markedLeftOverlap T x y a)*(1+t*markedRightOverlap T x y a))
      =(Fintype.card X:ℝ)+t*(∑ y,markedLeftOverlap T x y a)+
        t*(∑ y,markedRightOverlap T x y a)+t^2*(∑ y,markedLeftOverlap T x y a*markedRightOverlap T x y a) := by
    simp only [Finset.mul_sum]
    rw [← show (∑ _y : X, (1:ℝ))=Fintype.card X by simp]
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left hl ht,mul_le_mul_of_nonneg_left hr ht,
    mul_le_mul_of_nonneg_left hp (sq_nonneg t)]

/-- Include the same row, and the actual high-overlap other rows. -/
noncomputable def badRows (T : SolvedTable X A Z Y) (x : X) (H : ℝ) : Finset X :=
  Finset.univ.filter fun y => y=x ∨ H<overlapTotal T x y

omit [DecidableEq A] [Nonempty (Tuple Z)] in
theorem badRows_card_le (T : SolvedTable X A Z Y) (H : ℝ) (S : ℕ) (x : X)
    (h : ((Finset.univ.filter fun y : X => y≠x ∧ H<overlapTotal T x y).card)<S) :
    (badRows T x H).card≤S+1 := by
  classical
  have he : badRows T x H ⊆ insert x (Finset.univ.filter fun y : X => y≠x ∧ H<overlapTotal T x y) := by
    intro y hy
    rw [badRows] at hy
    rcases (Finset.mem_filter.mp hy).2 with he|hh
    · exact Finset.mem_insert.mpr (Or.inl he)
    · by_cases he : y=x
      · exact Finset.mem_insert.mpr (Or.inl he)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,hh⟩))
  exact (Finset.card_le_card he).trans ((Finset.card_insert_le _ _).trans (by omega))

variable [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] [Fintype Y] [Nonempty Y] [DecidableEq Y]

noncomputable def rowWitnessMean (A Y : Type u) [Fintype A] [Fintype Y]
    (d b k : ℕ) : ℝ :=
  ((Fintype.card A-1).choose (k-1):ℝ)*(b.descFactorial k:ℝ)^(d+1)/(Fintype.card Y:ℝ)^k

omit [Fintype X] [DecidableEq X] [Fintype (Tuple Z)] [Nonempty (Tuple Z)] [∀ i,Nonempty (Z i)] [Nonempty Y] [DecidableEq Y] in
/-- Literal second moment of the row counts: products of distinct rows are
bounded by the uniform diagonal bound using the pointwise square inequality. -/
theorem exceptional_pair_of_diagonal (T : SolvedTable X A Z Y) (a : A)
    (x y : X) (K : ℝ)
    (hx : uniformMean (fun s : UnweightedSample Z Y b => (rowMarkedCount (k:=k) T x a s)^2)≤K)
    (hy : uniformMean (fun s : UnweightedSample Z Y b => (rowMarkedCount (k:=k) T y a s)^2)≤K) :
    uniformMean (fun s : UnweightedSample Z Y b => rowMarkedCount (k:=k) T x a s*rowMarkedCount (k:=k) T y a s)≤K := by
  classical
  let f (s : UnweightedSample Z Y b) := rowMarkedCount (k:=k) T x a s
  let g (s : UnweightedSample Z Y b) := rowMarkedCount (k:=k) T y a s
  have h : uniformMean (fun s => f s*g s)≤uniformMean (fun s => (f s^2+g s^2)/2) :=
    uniformMean_mono (fun s => by nlinarith [sq_nonneg (f s-g s)])
  have he : uniformMean (fun s => (f s^2+g s^2)/2)=
    (uniformMean (fun s => f s^2)+uniformMean (fun s => g s^2))/2 := by
    unfold uniformMean
    rw [←Finset.sum_div,Finset.sum_add_distrib]
    ring
  rw [he] at h
  exact h.trans (by change uniformMean (fun s => f s^2)≤K at hx; change uniformMean (fun s => g s^2)≤K at hy; linarith)

omit [∀ i,Nonempty (Z i)] [Nonempty Y] [DecidableEq Y] in
/-- Actual marked second-moment proposition, assembling the precise ordinary
and diagonal row-pair estimates without assuming the final global moment. -/
theorem markedSecondMoment_of_pairs [Nonempty X] (T : SolvedTable X A Z Y)
    (a : A) (τ θ D M H : ℝ) (S : ℕ)
    (hτ : 0≤τ) (hθ : 0≤θ) (hD : 0≤D) (hM : 0≤M)
    (hν : 0<rowWitnessMean A Y d b k)
    (hbad : ∀ x, ((Finset.univ.filter fun y : X => y≠x ∧ H<overlapTotal T x y).card)<S)
    (hord : ∀ x y, x≠y → overlapTotal T x y≤H →
      uniformMean (fun s : UnweightedSample Z Y b => rowMarkedCount (k:=k) T x a s*rowMarkedCount (k:=k) T y a s)
      ≤(rowWitnessMean A Y d b k)^2*D*exp (τ*θ^2*H)*
        (1+τ*θ*markedLeftOverlap T x y a)*(1+τ*θ*markedRightOverlap T x y a))
    (hdiag : ∀ x, uniformMean (fun s : UnweightedSample Z Y b => (rowMarkedCount (k:=k) T x a s)^2)
      ≤rowWitnessMean A Y d b k*D*M) :
    uniformMean (fun s : UnweightedSample Z Y b => (totalMarkedCount (k:=k) T a s)^2)≤
      D*(exp (τ*θ^2*H)*(1+(Fintype.card A:ℝ)/(Fintype.card X:ℝ)*(2*τ*θ+τ^2*θ^2))
        +((S:ℝ)+1)*M/((Fintype.card X:ℝ)*rowWitnessMean A Y d b k))*
        ((Fintype.card X:ℝ)*rowWitnessMean A Y d b k)^2 := by
  classical
  let r : ℝ := Fintype.card A
  let R : ℝ := Fintype.card X
  let ν := rowWitnessMean A Y d b k
  let E := ν^2*D*exp (τ*θ^2*H)
  let K := ν*D*M
  let p (x y : X) := (1+τ*θ*markedLeftOverlap T x y a)*(1+τ*θ*markedRightOverlap T x y a)
  let v (x y : X) := uniformMean (fun s : UnweightedSample Z Y b => rowMarkedCount (k:=k) T x a s*rowMarkedCount (k:=k) T y a s)
  have hR : 0<R := by unfold R; exact_mod_cast Fintype.card_pos (α:=X)
  have hE : 0≤E := by unfold E; positivity
  have hK : 0≤K := by unfold K; positivity
  have hp (x y : X) : 0≤p x y := by
    obtain ⟨hL,_,hR, _⟩ := markedLeft_right_bounds T x y a
    unfold p; positivity
  have hpoint (x y : X) : v x y≤E*p x y+if y∈badRows T x H then K else 0 := by
    by_cases hb : y∈badRows T x H
    · have h := exceptional_pair_of_diagonal T a x y K (hdiag x) (hdiag y)
      exact h.trans (by simp [hb]; exact mul_nonneg hE (hp x y))
    · have hh : ¬(y=x ∨ H<overlapTotal T x y) := by simpa [badRows] using hb
      have h := hord x y (Ne.symm (fun hx => hh (Or.inl hx))) (le_of_not_gt (fun hy => hh (Or.inr hy)))
      simp only [hb,ite_false,add_zero]
      convert h using 1
      unfold E p ν
      ring
  have hrow (x : X) : (∑ y,v x y)≤E*(R+r*(2*(τ*θ)+(τ*θ)^2))+K*(S+1) := by
    calc
      _ ≤ ∑ y, (E*p x y+if y∈badRows T x H then K else 0) := Finset.sum_le_sum fun y _ => hpoint x y
      _ = E*(∑ y,p x y)+K*((badRows T x H).card:ℝ) := by
        rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter,Finset.sum_const]
        simp [mul_comm]
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (by simpa [p,R,r,mul_assoc] using marked_row_product_sum T x a (τ*θ) (mul_nonneg hτ hθ)) hE)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast badRows_card_le T H S x (hbad x)) hK)
  have he : uniformMean (fun s : UnweightedSample Z Y b => (totalMarkedCount (k:=k) T a s)^2)=∑ x,∑ y,v x y := by
    have hp' (s : UnweightedSample Z Y b) : (totalMarkedCount (k:=k) T a s)^2=
        ∑ x,∑ y,rowMarkedCount (k:=k) T x a s*rowMarkedCount (k:=k) T y a s := by
      unfold totalMarkedCount; rw [pow_two,Finset.sum_mul]; simp only [Finset.mul_sum]
    simp_rw [hp',uniformMean_sum]
    rfl
  rw [he]
  calc
    _ ≤ ∑ _x : X, (E*(R+r*(2*(τ*θ)+(τ*θ)^2))+K*(S+1)) := Finset.sum_le_sum fun x _ => hrow x
    _ = R*(E*(R+r*(2*(τ*θ)+(τ*θ)^2))+K*(S+1)) := by simp [R]; ring
    _ = _ := by unfold R r E ν K; field_simp [hR.ne',hν.ne'] ; ring

end SharpSparseBases
