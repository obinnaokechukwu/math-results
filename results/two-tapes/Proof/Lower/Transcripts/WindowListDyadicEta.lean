module

public import WindowListFromGuessCount

import DyadicEtaBudget
import FiniteCountAlgebra
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! Conditional dyadic bound for the actual finite exceptional set. -/

namespace TwoTapes.WindowList

open scoped BigOperators
open TwoTapes.DyadicEtaBudget

/-- A disjoint list of full length-l windows uses s*l actual bit cells. -/
theorem disjoint_start_count_zero_of_no_room {N l s : Nat} (hCrowd : N < s * l) :
    disjointStartCount N l s = 0 := by
  classical
  let A := Fin s → WindowStart N l
  have hNo (a : A) (hDisjoint : DisjointWindows a) : False := by
    let f (u : Fin s × Fin l) : Fin N := (a u.1).addr u.2
    have hInj : Function.Injective f := by
      rintro ⟨i, u⟩ ⟨j, v⟩ he
      have hPos : (a i).val.val + u.val = (a j).val.val + v.val :=
        congrArg (fun z : Fin N => z.val) he
      have hEq : i = j := by
        by_cases h : i = j
        · exact h
        · have hu := u.isLt
          have hv := v.isLt
          rcases hDisjoint h with hLeft | hRight <;> omega
      subst j
      have hUV : u = v := Fin.ext (Nat.add_left_cancel hPos)
      subst v
      rfl
    have hFits : s * l ≤ N := by
      simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective f hInj
    omega
  have hEmpty (a : A) : DisjointWindows a ↔ False :=
    ⟨hNo a, fun h => False.elim h⟩
  change countWhere (fun a : A => DisjointWindows a) = 0
  rw [countWhere_congr hEmpty]
  let _ : IsEmpty {a : A // False} := ⟨fun a => a.property⟩
  exact (countWhere_eq_card _ _).trans Fintype.card_eq_zero

private theorem nat_sum_mul {ι : Type*} (A : Finset ι) (f : ι → Nat) (q : Nat) :
    (∑ a ∈ A, f a) * q = ∑ a ∈ A, f a * q := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, Nat.add_mul, ih, Finset.sum_insert hi]

/-- The exact exceptional event on all kappa independently uniform S-bit-indexed
words, with all descriptions, candidate advice and disjoint starts as in the
paper. Cross multiplication removes rational division. The only remaining
per-guess input is a uniform dyadic count bound with exponent E. The lemma
uses the actual disjoint-start count, so scales with no room contribute zero. -/
theorem finite_bad_data_dyadic_eta {κ : Nat} {scales : Finset Nat}
    (c : Cutoffs scales) (decode : FiniteDecoder κ c)
    (S D mMin c1 C num den : Nat) (q E : ↥scales → Nat)
    (hκ : 0 < κ) (hDen : 0 < den) (hCard : scales.card ≤ S)
    (hs : c.listLength = C * D)
    (hList : (c1 + 2) * den ≤ C * num)
    (hMin : ∀ m : ↥scales, mMin ≤ m.val)
    (hDesc : ∀ m : ↥scales, c.desc m ≤ c1 * D * m.val)
    (hScale : ∀ m : ↥scales, den * (S + 1) ≤ num * m.val)
    (hAdvice : ∀ m : ↥scales, den * c.advice m ≤ num * m.val)
    (hTailCut : ∀ m : ↥scales, 4 * num * m.val ≤ den * E m)
    (hDyadic : ∀ m : ↥scales, q m * 2 ^ E m ≤ 2 ^ (m.val / 16))
    (hTail : ∀ (m : ↥scales) (g : Guess (m.val / 16) (m.val / 64)),
      countWhere (fun w => g.disagreements w ≤ c.errors m) ≤ q m) :
    countWhere (finiteBadData (N := 2 ^ S) decode) * 2 ^ (2 * D * mMin) ≤
      κ * S * 2 ^ (κ * 2 ^ S + 1) := by
  classical
  let N := 2 ^ S
  let s := c.listLength
  let term (m : ↥scales) := κ * ((2 ^ (c.desc m + 1) - 1) *
    (disjointStartCount N (m.val / 16) s *
      ((2 ^ (c.advice m + 1) - 1) * q m) ^ s *
      2 ^ (N - s * (m.val / 16)) * 2 ^ ((κ - 1) * N)))
  have hBad : countWhere (finiteBadData (N := N) decode) ≤ ∑ m : ↥scales, term m :=
    finite_bad_event_card_from_guess_count c decode q hTail
  have hTerm (m : ↥scales) :
      term m * 2 ^ (2 * D * mMin) ≤ κ * 2 ^ (κ * N + 1) := by
    let l := m.val / 16
    let A := c.advice m
    let B := c.desc m
    by_cases hRoom : s * l ≤ N
    · have hStart :=
        disjoint_start_count_le_pow N l s
      have hA : ((2 ^ (A + 1) - 1) * q m) ^ s ≤ (2 ^ (A + 1) * q m) ^ s :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) s
      have hB : 2 ^ (B + 1) - 1 ≤ 2 ^ (B + 1) := Nat.sub_le _ _
      have hReplace :
          term m ≤ κ * (2 ^ (B + 1) *
            (N ^ s * (2 ^ (A + 1) * q m) ^ s * 2 ^ (N - s * l) * 2 ^ ((κ - 1) * N))) :=
        Nat.mul_le_mul_left κ (Nat.mul_le_mul hB
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hStart hA))))
      have hMinPow : 2 ^ (2 * D * mMin) ≤ 2 ^ (2 * D * m.val) :=
        Nat.pow_le_pow_right (by decide : (0 : Nat) < 2) (Nat.mul_le_mul_left _ (hMin m))
      have hExponent :
          B + 1 + s * S + s * (A + 1) + 2 * D * m.val ≤ s * E m + 1 :=
        window_union_exponent_le S D m.val c1 C s A B (E m) num den hDen hs hList
          (hDesc m) (hScale m) (hAdvice m) (hTailCut m)
      calc
        _ ≤ (κ * (2 ^ (B + 1) *
            (N ^ s * (2 ^ (A + 1) * q m) ^ s * 2 ^ (N - s * l) * 2 ^ ((κ - 1) * N)))) *
            2 ^ (2 * D * m.val) := Nat.mul_le_mul hReplace hMinPow
        _ = κ * (2 ^ (B + 1 + s * S + s * (A + 1) + 2 * D * m.val) * q m ^ s *
          2 ^ (N - s * l) * 2 ^ ((κ - 1) * N)) :=
          dyadic_window_term_factor κ S D m.val l s A B (q m)
        _ ≤ _ := dyadic_count_remove_tail κ N l s
          (B + 1 + s * S + s * (A + 1) + 2 * D * m.val) (E m) (q m) hκ hRoom hExponent (hDyadic m)
    · have hZero : disjointStartCount N l s = 0 :=
        disjoint_start_count_zero_of_no_room (Nat.lt_of_not_ge hRoom)
      change (κ * ((2 ^ (B + 1) - 1) * (disjointStartCount N l s *
        ((2 ^ (A + 1) - 1) * q m) ^ s * 2 ^ (N - s * l) * 2 ^ ((κ - 1) * N)))) *
        2 ^ (2 * D * mMin) ≤ κ * 2 ^ (κ * N + 1)
      rw [hZero]
      simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_le]
  calc
    _ ≤ (∑ m : ↥scales, term m) * 2 ^ (2 * D * mMin) := Nat.mul_le_mul_right _ hBad
    _ = ∑ m : ↥scales, term m * 2 ^ (2 * D * mMin) := nat_sum_mul Finset.univ term _
    _ ≤ ∑ _m : ↥scales, κ * 2 ^ (κ * N + 1) := Finset.sum_le_sum fun m _ => hTerm m
    _ = scales.card * (κ * 2 ^ (κ * N + 1)) := by
      simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, Fintype.card_coe]
    _ ≤ S * (κ * 2 ^ (κ * N + 1)) := Nat.mul_le_mul_right _ hCard
    _ = _ := by change S * (κ * 2 ^ (κ * N + 1)) = κ * S * 2 ^ (κ * N + 1); ac_rfl

end TwoTapes.WindowList
