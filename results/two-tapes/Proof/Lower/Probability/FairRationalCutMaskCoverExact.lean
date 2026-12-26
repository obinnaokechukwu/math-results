module

public import FairRationalCutCore
public import FairRationalPremeasure
public import FairPrefixMaskEventsCore

@[expose] public section

namespace FairPrefixMasks

open FairRationalCut

abbrev CutStream := Nat → Bool
abbrev TypedCoverMask := Σ n : Nat, Mask n

/-- A countable cover by literal finite prefix masks of heterogeneous
depth, not a sequence of arbitrary numerical prices. -/
structure RationalMaskCover (S : CutStream → Prop) where
  masks : Nat → TypedCoverMask
  covers : ∀ x, S x → ∃ i, maskEventPred (masks i).2 x

theorem ratWeight_nonnegative {n : Nat} (m : Mask n) : 0 ≤ ratWeight m := by
  unfold ratWeight
  rw [Rat.mkRat_eq_div, Rat.div_def]
  have denom : (0 : Rat) < ((2^n : Nat) : Rat) :=
    Rat.natCast_lt_natCast.mpr (Nat.two_pow_pos n)
  exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (Int.natCast_nonneg _))
    (Rat.le_of_lt (Rat.inv_pos.mpr denom))

private theorem listSum_nonnegative (xs : List Rat)
    (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.sum := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    exact Rat.add_nonneg (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

def ratPrefixCost (f : Nat → Rat) (N : Nat) : Rat :=
  (List.ofFn (fun i : Fin N => f i.val)).sum

theorem ratPrefixCost_nonnegative (f : Nat → Rat) (hf : ∀ i, 0 ≤ f i) (N : Nat) :
    0 ≤ ratPrefixCost f N := by
  apply listSum_nonnegative
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact hf i.val

def rationalMaskCoverCost {S : CutStream → Prop} (c : RationalMaskCover S) : Cut :=
  iSup (fun N => ofRat (ratPrefixCost (fun j => ratWeight (c.masks j).2) N)
    (ratPrefixCost_nonnegative _ (fun j => ratWeight_nonnegative (c.masks j).2) N))

/-- The genuine countable covering cost before proving Carathéodory
and countable additivity; no sigma algebra or finitely additive law is a premise. -/
def rationalMaskOuterCost (S : CutStream → Prop) : Cut :=
  iInf (fun c : RationalMaskCover S => rationalMaskCoverCost c)

def ratMaskWeightCut {n : Nat} (m : Mask n) : Cut :=
  ofRat (ratWeight m) (ratWeight_nonnegative m)

private def singletonMaskCover {n : Nat} (m : Mask n) : RationalMaskCover (maskEventPred m) :=
  { masks := fun
      | 0 => ⟨n, m⟩
      | _+1 => ⟨0, Mask.leaf false⟩
    covers := fun _ hx => ⟨0, hx⟩ }

private def oneWeight (w : Rat) : Nat → Rat
  | 0 => w
  | _+1 => 0

private theorem ratPrefixCost_all_zero (N : Nat) :
    ratPrefixCost (fun _ => 0) N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    unfold ratPrefixCost
    rw [List.ofFn_succ, List.sum_cons]
    change (0 : Rat) + ratPrefixCost (fun _ => 0) N = 0
    rw [ih, Rat.zero_add]

private theorem ratPrefixCost_oneWeight (w : Rat) (N : Nat) :
    ratPrefixCost (oneWeight w) (N+1) = w := by
  unfold ratPrefixCost
  rw [List.ofFn_succ, List.sum_cons]
  change w + ratPrefixCost (fun _ => 0) N = w
  rw [ratPrefixCost_all_zero, Rat.add_zero]

private theorem singletonMaskCoverCost_le {n : Nat} (m : Mask n) :
    rationalMaskCoverCost (singletonMaskCover m) ≤ ratMaskWeightCut m := by
  unfold rationalMaskCoverCost
  apply iSup_le
  intro N
  apply (ofRat_le_iff _ _).2
  have fn : (fun j => ratWeight ((singletonMaskCover m).masks j).2) = oneWeight (ratWeight m) := by
    funext j
    cases j with
    | zero => rfl
    | succ j => simp [singletonMaskCover, oneWeight, ratWeight, count]
  rw [fn]
  cases N with
  | zero => exact ratWeight_nonnegative m
  | succ N => rw [ratPrefixCost_oneWeight]; exact Rat.le_refl

/-- Authentic checked cover compactness pays the exact lower direction.
Upper direction uses one genuine mask followed by empty masks. -/
theorem rationalMaskOuterCost_mask {n : Nat} (m : Mask n) :
    rationalMaskOuterCost (maskEventPred m) = ratMaskWeightCut m := by
  apply FairRationalCut.ext
  intro q
  constructor
  · intro h
    exact singletonMaskCoverCost_le m q
      (iInf_le (fun c : RationalMaskCover (maskEventPred m) => rationalMaskCoverCost c)
        (singletonMaskCover m) q h)
  · apply le_iInf (ratMaskWeightCut m)
      (fun c : RationalMaskCover (maskEventPred m) => rationalMaskCoverCost c) ?_ q
    intro c
    obtain ⟨N, _, hN⟩ :=
      ratWeight_le_initial_cover_cost m (fun j => (c.masks j).1) (fun j => (c.masks j).2) c.covers
    have pay : ratMaskWeightCut m ≤
        ofRat (ratPrefixCost (fun j => ratWeight (c.masks j).2) N)
          (ratPrefixCost_nonnegative _ (fun j => ratWeight_nonnegative (c.masks j).2) N) :=
      (ofRat_le_iff _ _).2 hN
    intro u hu
    exact le_iSup
      (fun K => ofRat (ratPrefixCost (fun j => ratWeight (c.masks j).2) K)
        (ratPrefixCost_nonnegative _ (fun j => ratWeight_nonnegative (c.masks j).2) K)) N u
      (pay u hu)

theorem rationalMaskOuterCost_mono {S T : CutStream → Prop}
    (h : ∀ x, S x → T x) : rationalMaskOuterCost S ≤ rationalMaskOuterCost T := by
  apply le_iInf
  intro c
  let restricted : RationalMaskCover S :=
    { masks := c.masks, covers := fun x hx => c.covers x (h x hx) }
  exact iInf_le (fun d : RationalMaskCover S => rationalMaskCoverCost d) restricted

theorem rationalMaskOuterCost_prefix (s : CutStream) (n : Nat) :
    rationalMaskOuterCost (fun x => ∀ j, j < n → x j = s j) =
      ratMaskWeightCut (prefixMask s n 0) := by
  have h : maskEventPred (prefixMask s n 0) = (fun x => ∀ j, j < n → x j = s j) :=
    funext (fun x => propext (maskEventPred_prefix s x))
  rw [← h]
  exact rationalMaskOuterCost_mask _

end FairPrefixMasks
