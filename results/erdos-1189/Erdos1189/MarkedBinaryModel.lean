module
public import Erdos1189.DigitModel
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- Constant ambient digit labels, even after a contraction. The prime digit
    is none; binary digits are some i, indexed from zero. -/
abbrev BinaryPrimeDigit := Option ℕ

/-- The unique mark is none. All other labels retain their original height and
    their pure/mixed type, including an original row coinciding with the mark. -/
abbrev MarkedRow := Option (Bool × ℕ)

def binaryPrimeAlphabet (p : ℕ) : BinaryPrimeDigit → ℕ
  | none => p
  | some _ => 2

def binaryPrefix (a : ℕ) : Finset BinaryPrimeDigit :=
  (Finset.range a).image some

def binaryPrimeSupport (mixed : Bool) (a : ℕ) : Finset BinaryPrimeDigit :=
  if mixed then insert none (binaryPrefix a) else binaryPrefix a

def markedSupport (mixed : Bool) (a : ℕ) : MarkedRow → Finset BinaryPrimeDigit
  | none => binaryPrimeSupport mixed a
  | some (b,h) => binaryPrimeSupport b h

def pureRows (P : Finset ℕ) : Finset MarkedRow :=
  P.image (fun h => some (false,h))

def mixedRows (B : Finset ℕ) : Finset MarkedRow :=
  B.image (fun h => some (true,h))

def markedRows (P B : Finset ℕ) : Finset MarkedRow :=
  insert none (pureRows P ∪ mixedRows B)

@[simp] theorem mem_binaryPrefix_some (a i : ℕ) :
    some i ∈ binaryPrefix a ↔ i < a := by simp [binaryPrefix]

@[simp] theorem none_notMem_binaryPrefix (a : ℕ) :
    none ∉ binaryPrefix a := by simp [binaryPrefix]

@[simp] theorem none_mem_binaryPrimeSupport (b : Bool) (h : ℕ) :
    none ∈ binaryPrimeSupport b h ↔ b = true := by
  cases b <;> simp [binaryPrimeSupport]

@[simp] theorem some_mem_binaryPrimeSupport (b : Bool) (h i : ℕ) :
    some i ∈ binaryPrimeSupport b h ↔ i < h := by
  cases b <;> simp [binaryPrimeSupport]

@[simp] theorem mark_mem_markedRows (P B : Finset ℕ) : none ∈ markedRows P B := by
  simp [markedRows]

@[simp] theorem pure_mem_markedRows (P B : Finset ℕ) (h : ℕ) :
    some (false,h) ∈ markedRows P B ↔ h ∈ P := by
  simp [markedRows,pureRows,mixedRows]

@[simp] theorem mixed_mem_markedRows (P B : Finset ℕ) (h : ℕ) :
    some (true,h) ∈ markedRows P B ↔ h ∈ B := by
  simp [markedRows,pureRows,mixedRows]

theorem markedRows_card (P B : Finset ℕ) :
    (markedRows P B).card = 1 + P.card + B.card := by
  have hn : (none : MarkedRow) ∉ pureRows P ∪ mixedRows B := by
    simp [pureRows,mixedRows]
  have hD : Disjoint (pureRows P) (mixedRows B) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨h,_,hh⟩ := Finset.mem_image.mp hx
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hy
    rw [← hh] at hk
    simp at hk
  have hp : (pureRows P).card = P.card :=
    Finset.card_image_of_injective _ (by intro x y h; simpa using h)
  have hb : (mixedRows B).card = B.card :=
    Finset.card_image_of_injective _ (by intro x y h; simpa using h)
  rw [markedRows,Finset.card_insert_of_notMem hn,Finset.card_union_of_disjoint hD,hp,hb]
  omega

theorem markedSupport_subset (a : ℕ) (P B : Finset ℕ)
    (hP : ∀ h∈P, h≤a) (hB : ∀ h∈B, h≤a)
    {r : MarkedRow} (hr : r∈markedRows P B) :
    markedSupport true a r ⊆ binaryPrimeSupport true a := by
  cases r with
  | none => exact fun _ h => h
  | some r =>
    rcases r with ⟨b,h⟩
    have hle : h ≤ a := by
      cases b with
      | false => exact hP h ((pure_mem_markedRows P B h).mp hr)
      | true => exact hB h ((mixed_mem_markedRows P B h).mp hr)
    intro i hi
    cases i with
    | none => simp
    | some i =>
      change some i ∈ binaryPrimeSupport b h at hi
      exact (some_mem_binaryPrimeSupport true a i).mpr
        (lt_of_lt_of_le ((some_mem_binaryPrimeSupport b h i).mp hi) hle)

theorem markedUsedDigits (a : ℕ) (P B : Finset ℕ)
    (hP : ∀ h∈P,h≤a) (hB : ∀ h∈B,h≤a) :
    usedDigits (markedSupport true a) (markedRows P B) =
      binaryPrimeSupport true a := by
  ext i
  rw [mem_usedDigits]
  constructor
  · rintro ⟨r,hr,hi⟩
    exact markedSupport_subset a P B hP hB hr hi
  · intro hi
    exact ⟨none,mark_mem_markedRows P B,hi⟩

theorem primeIncidentRows (a : ℕ) (P B : Finset ℕ) :
    incidentRows (markedSupport true a) (markedRows P B) {none} =
      markedRows ∅ B := by
  classical
  ext r
  simp only [mem_incidentRows, Finset.disjoint_singleton_right, not_not]
  cases r with
  | none => simp [markedSupport]
  | some q =>
    rcases q with ⟨b,h⟩
    cases b <;> simp [markedSupport]

theorem binaryIncidentRows (a i : ℕ) (hi : i < a) (P B : Finset ℕ) :
    incidentRows (markedSupport true a) (markedRows P B) {some i} =
      markedRows (P.filter fun h => i<h) (B.filter fun h => i<h) := by
  classical
  ext r
  simp only [mem_incidentRows,Finset.disjoint_singleton_right,not_not]
  cases r with
  | none => simp [markedSupport,hi]
  | some q =>
    rcases q with ⟨b,h⟩
    cases b <;> simp [markedSupport,Finset.mem_filter]

/-- Equality in the cost bound for a marked binary-prefix state with
    the additional prime digit. -/
theorem markedDigitCost (p a : ℕ) :
    digitCost (binaryPrimeAlphabet p) (binaryPrimeSupport true a) =
      a + (p-1) := by
  have hn : none ∉ binaryPrefix a := none_notMem_binaryPrefix a
  have hcard : (binaryPrefix a).card = a := by
    rw [binaryPrefix,Finset.card_image_of_injective _ (Option.some_injective ℕ),Finset.card_range]
  have hsum : (∑ i ∈ binaryPrefix a, (binaryPrimeAlphabet p i - 1)) = a := by
    calc
      _ = ∑ _i ∈ binaryPrefix a, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i hi
        cases i with
        | none => exact False.elim (hn hi)
        | some i => rfl
      _ = a := by simp [hcard]
  change (∑ i ∈ insert none (binaryPrefix a), (binaryPrimeAlphabet p i - 1)) = a + (p-1)
  rw [Finset.sum_insert hn,hsum]
  exact Nat.add_comm _ _

end Erdos1189
