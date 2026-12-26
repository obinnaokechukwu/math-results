module

public import Init

@[expose] public section

/-! Exact balanced-rate window positions with denominator 4b. -/

namespace TwoTapes.BalancedRateWindows

def prefixSigns (half : Nat) : Nat → Int
  | 0 => 0
  | j + 1 => prefixSigns half j + if j < half then 1 else -1

def signedChildPops (unit half : Nat) (base : Int) (label j : Nat) : Int :=
  (unit : Int) * (base + (label : Int) * (if j < half then 1 else -1))

def signedPrefixPops (unit half : Nat) (base : Int) (label : Nat) : Nat → Int
  | 0 => 0
  | j + 1 => signedPrefixPops unit half base label j + signedChildPops unit half base label j

/-- The zero-based start; the manuscript's displayed one-based bit index
is one plus this number. Here m = 4b*unit and base is the numerator of
the parent rate over denominator 4b. -/
def labelWindowStart (before b unit base j label : Nat) : Nat :=
  before + unit * (j * base + min j (b - j) * label)

theorem prefix_signs_triangle (half j : Nat) (hBound : j ≤ 2 * half) :
    prefixSigns half j = (min j (2 * half - j) : Nat) := by
  induction j with
  | zero => simp [prefixSigns]
  | succ j ih =>
    have hj : j ≤ 2 * half := by omega
    by_cases h : j < half
    · have hm0 : j ≤ 2 * half - j := by omega
      have hm1 : j + 1 ≤ 2 * half - (j + 1) := by omega
      simp only [prefixSigns, ite_eq_left h, ih hj, Nat.min_eq_left hm0,
        Nat.min_eq_left hm1, Int.natCast_succ]
    · have hm0 : 2 * half - j ≤ j := by omega
      have hm1 : 2 * half - (j + 1) ≤ j + 1 := by omega
      simp only [prefixSigns, ite_eq_right h, ih hj,
        Nat.min_eq_right hm0, Nat.min_eq_right hm1]
      omega

theorem prefix_pops_signed_formula (unit half : Nat) (base : Int) (label j : Nat) :
    signedPrefixPops unit half base label j =
      (unit : Int) * ((j : Int) * base + prefixSigns half j * (label : Int)) := by
  induction j with
  | zero => simp [signedPrefixPops, prefixSigns]
  | succ j ih =>
    simp only [signedPrefixPops, signedChildPops, ih, prefixSigns, Int.natCast_succ,
      Int.add_mul, Int.mul_add, Int.one_mul]
    ac_rfl

/-- Summing the first and second halves cancels the entire label
contribution at a true parent boundary. -/
theorem parent_label_cancels (unit half : Nat) (base : Int) (label : Nat) :
    signedPrefixPops unit half base label (2 * half) =
      (unit : Int) * ((2 * half : Nat) : Int) * base := by
  have ht := prefix_signs_triangle half (2 * half) (Nat.le_refl _)
  rw [prefix_pops_signed_formula, ht]
  simp [Int.mul_assoc]

theorem label_window_start_formula (before unit base half j label : Nat)
    (hBound : j ≤ 2 * half) :
    (labelWindowStart before (2 * half) unit base j label : Int) =
      (before : Int) + signedPrefixPops unit half (base : Int) label j := by
  rw [prefix_pops_signed_formula, prefix_signs_triangle half j hBound]
  simp only [labelWindowStart, Int.natCast_add, Int.natCast_mul]

/-- If b=4a and m=4b*unit, the exact window length m/16 is a*unit. -/
theorem quarter_window_length (a unit : Nat) :
    (4 * (4 * a) * unit) / 16 = a * unit := by
  have hf : 4 * (4 * a) * unit = (4 * 4) * (a * unit) := by ac_rfl
  rw [hf]
  change 16 * (a * unit) / 16 = a * unit
  exact Nat.mul_div_cancel_left _ (by decide)

private theorem label_start_monotone (before b unit base j x y : Nat) (h : x ≤ y) :
    labelWindowStart before b unit base j x ≤ labelWindowStart before b unit base j y := by
  unfold labelWindowStart
  have hm := Nat.mul_le_mul_left (min j (b - j)) h
  exact Nat.add_le_add_left (Nat.mul_le_mul_left unit (Nat.add_le_add_left hm (j * base))) before

/-- In the middle half, successive labels separate the starts by at
least a full window. The order is a genuine interval separation, not
just inequality of two choices. -/
theorem middle_labels_separate_windows (before a unit base j x y : Nat)
    (hLo : a ≤ j) (hHi : j < 3 * a) (hXY : x < y) :
    labelWindowStart before (4 * a) unit base j x + a * unit ≤
      labelWindowStart before (4 * a) unit base j y := by
  let slope := min j (4 * a - j)
  have hs : a ≤ slope := Nat.le_min_of_le_of_le hLo (by omega)
  have hWidth : a * unit ≤ unit * slope := by
    rw [Nat.mul_comm a unit]
    exact Nat.mul_le_mul_left unit hs
  calc
    _ ≤ labelWindowStart before (4 * a) unit base j x + unit * slope :=
      Nat.add_le_add_left hWidth _
    _ = labelWindowStart before (4 * a) unit base j (x + 1) := by
      unfold labelWindowStart
      change before + unit * (j * base + slope * x) + unit * slope =
        before + unit * (j * base + slope * (x + 1))
      simp only [Nat.mul_add, Nat.mul_one]
      ac_rfl
    _ ≤ _ := label_start_monotone before (4 * a) unit base j (x + 1) y hXY

private theorem signed_path_sum_bound (steps : List Int) (r : Nat)
    (h : ∀ e ∈ steps, -(r : Int) ≤ e ∧ e ≤ (r : Int)) :
    -((steps.length : Int) * (r : Int)) ≤ steps.sum ∧
      steps.sum ≤ (steps.length : Int) * (r : Int) := by
  induction steps with
  | nil => simp
  | cons e tail ih =>
    have he := h e (List.mem_cons_self)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem e hx))
    simp only [List.length_cons, List.sum_cons, Int.natCast_add_one, Int.add_mul, Int.one_mul]
    constructor <;> omega

/-- A depth at most D with label radius r and Dr<=b keeps the actual
numerator rooted at 2b in [b,3b], i.e. the required rates [1/4,3/4]. -/
theorem rate_path_stays_in_quarters (b D r : Nat) (steps : List Int)
    (hDepth : steps.length ≤ D) (hBudget : D * r ≤ b)
    (hStep : ∀ e ∈ steps, -(r : Int) ≤ e ∧ e ≤ (r : Int)) :
    (b : Int) ≤ 2 * (b : Int) + steps.sum ∧
      2 * (b : Int) + steps.sum ≤ 3 * (b : Int) := by
  have hBound := signed_path_sum_bound steps r hStep
  have hSizeNat : steps.length * r ≤ b := Nat.le_trans (Nat.mul_le_mul_right r hDepth) hBudget
  have hSize : (steps.length : Int) * (r : Int) ≤ (b : Int) := by
    rw [← Int.natCast_mul]
    exact Int.ofNat_le.mpr hSizeNat
  constructor <;> omega

end TwoTapes.BalancedRateWindows
