module

public import Init

@[expose] public section

/-! Exact integer cutoffs for the literal staged decoder advice. -/

namespace TwoTapes.AlphaAdviceBudget

def metadata (p κ c S m leafLen : Nat) : Nat :=
  c + p + (3 + 3 * p + κ * (2 + m / leafLen)) * (S + 2)

def metadataCoefficient (p κ c : Nat) : Nat := c + p + 3 + 3 * p + 3 * κ

/-- Since a child meets at least one leaf, all fixed and leaf metadata
are bounded by one constant times (S+2) times the number of whole leaves. -/
theorem exact_metadata_upper (p κ c S m leafLen : Nat) (hLeaf : 0 < leafLen)
    (hSize : leafLen ≤ m) :
    metadata p κ c S m leafLen ≤ metadataCoefficient p κ c * (S + 2) * (m / leafLen) := by
  let k := m / leafLen
  let w := S + 2
  let fixed := c + p
  let head := 3 + 3 * p
  have hk : 1 ≤ k := (Nat.le_div_iff_mul_le hLeaf).mpr (by simpa using hSize)
  have hw : 1 ≤ w := by
    dsimp only [w]
    omega
  have hk3 : 2 + k ≤ 3 * k := by omega
  have hF : fixed ≤ fixed * w * k := by
    calc
      _ = fixed * 1 * 1 := by simp
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left fixed hw) hk
  have hH : head + κ * (2 + k) ≤ (head + 3 * κ) * k := by
    have he : head ≤ head * k := by simpa using Nat.mul_le_mul_left head hk
    calc
      _ ≤ head * k + κ * (3 * k) :=
        Nat.add_le_add he (Nat.mul_le_mul_left κ hk3)
      _ = head * k + (3 * κ) * k := by ac_rfl
      _ = _ := (Nat.add_mul head (3 * κ) k).symm
  change fixed + (head + κ * (2 + k)) * w ≤ metadataCoefficient p κ c * w * k
  calc
    _ ≤ fixed * w * k + ((head + 3 * κ) * k) * w :=
      Nat.add_le_add hF (Nat.mul_le_mul_right w hH)
    _ = _ := by
      dsimp only [fixed, head, metadataCoefficient]
      simp only [Nat.add_mul]
      ac_rfl

/-- The concrete source threshold for alpha=num/den. A true overlap
rho satisfying delta supplies at most alpha*m/4 work-symbol bits.
The finite scale condition reserves at most another alpha*m/4 for
metadata, so the actual literal packet fits floor(alpha*m). -/
theorem literal_advice_within_alpha (p κ c S m leafLen β rho wire num den : Nat)
    (hp : 0 < p) (hDen : 0 < den) (hLeaf : 0 < leafLen) (hSize : leafLen ≤ m)
    (hWire : wire ≤ metadata p κ c S m leafLen + β * rho)
    (hScale : (4 * den) * metadataCoefficient p κ c * (S + 2) ≤ num * leafLen)
    (hOverlap : (4 * den) * (p * β + 1) * rho ≤ num * m) :
    wire ≤ (num * m) / den := by
  let k := m / leafLen
  let H := metadata p κ c S m leafLen
  let C := metadataCoefficient p κ c
  have hMeta : (4 * den) * H ≤ num * m := by
    calc
      _ ≤ (4 * den) * (C * (S + 2) * k) :=
        Nat.mul_le_mul_left _ (exact_metadata_upper p κ c S m leafLen hLeaf hSize)
      _ = ((4 * den) * C * (S + 2)) * k := by ac_rfl
      _ ≤ (num * leafLen) * k := Nat.mul_le_mul_right _ hScale
      _ = num * (k * leafLen) := by ac_rfl
      _ ≤ num * m := Nat.mul_le_mul_left _ (Nat.div_mul_le_self m leafLen)
  have hβ : β ≤ p * β + 1 := by
    have hOne : 1 ≤ p := hp
    have h := Nat.mul_le_mul_right β hOne
    simp only [Nat.one_mul] at h
    exact Nat.le_trans h (Nat.le_succ _)
  have hPaid : (4 * den) * (β * rho) ≤ num * m := by
    calc
      _ = ((4 * den) * β) * rho := by ac_rfl
      _ ≤ ((4 * den) * (p * β + 1)) * rho :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hβ)
      _ ≤ _ := hOverlap
  have hBoth : 4 * (den * (H + β * rho)) ≤ num * m + num * m := by
    calc
      _ = (4 * den) * H + (4 * den) * (β * rho) := by simp only [Nat.mul_assoc, Nat.mul_add]
      _ ≤ _ := Nat.add_le_add hMeta hPaid
  have hCut : den * (H + β * rho) ≤ num * m := by omega
  apply (Nat.le_div_iff_mul_le hDen).mpr
  rw [Nat.mul_comm wire den]
  exact Nat.le_trans (Nat.mul_le_mul_left den hWire) hCut

/-- A simple exact eventual bound used only for the original integer
scale cutoffs: from n=4 onward 2^n dominates n^2. -/
theorem square_le_two_pow_from_four (n : Nat) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : 4 ≤ n
    · have hBig : 3 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
      have hExp : (n + 1) ^ 2 = n * n + (n + n) + 1 := by
        simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        ac_rfl
      have hStep : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by
        rw [hExp, Nat.pow_two]
        omega
      calc
        _ ≤ 2 * n ^ 2 := hStep
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 (ih hn)
        _ = _ := by rw [Nat.pow_succ, Nat.mul_comm]
    · have hFour : n + 1 = 4 := by omega
      change (n + 1) ^ 2 ≤ 2 ^ (n + 1)
      rw [hFour] <;> decide

/-- Explicit eventual threshold for the metadata. The paper ensures
n0 >= sqrt(N), so the weaker integer lower bound 2^(S/2) suffices. -/
theorem advice_metadata_scale_eventually_fits (p κ c S leafLen num den : Nat)
    (hNum : 0 < num) (hHalf : 4 ≤ S / 2)
    (hThreshold : 12 * den * metadataCoefficient p κ c ≤ S / 2)
    (hLeaf : 2 ^ (S / 2) ≤ leafLen) :
    (4 * den) * metadataCoefficient p κ c * (S + 2) ≤ num * leafLen := by
  let n := S / 2
  let C := metadataCoefficient p κ c
  have hLinear : S + 2 ≤ 3 * n := by
    dsimp only [n]
    omega
  have hThree : (4 * den) * C * (3 * n) = (12 * den * C) * n := by
    have hC : (12 : Nat) = 4 * 3 := rfl
    rw [hC]
    ac_rfl
  have hOne : 1 ≤ num := hNum
  calc
    _ ≤ (4 * den) * C * (3 * n) := Nat.mul_le_mul_left _ hLinear
    _ = (12 * den * C) * n := hThree
    _ ≤ n * n := Nat.mul_le_mul_right n hThreshold
    _ = n ^ 2 := (Nat.pow_two n).symm
    _ ≤ 2 ^ n := square_le_two_pow_from_four n hHalf
    _ ≤ leafLen := hLeaf
    _ ≤ num * leafLen := by simpa using Nat.mul_le_mul_right leafLen hOne

/-- The fixed source description budget leaves room for later encoder modes. -/
theorem paper_description_cutoff (p κ β R count : Nat)
    (hCount : count ≤ (4 * p * β) * R) :
    count ≤ (4 * p * β + κ + 4) * R := by
  exact Nat.le_trans hCount (Nat.mul_le_mul_right R (by omega))

end TwoTapes.AlphaAdviceBudget
