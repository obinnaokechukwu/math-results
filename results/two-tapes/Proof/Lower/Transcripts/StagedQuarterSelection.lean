module

public import StagedLeafCommands

@[expose] public section

/-! Select exactly the first ν initial-quarter query stages after a leaf boundary. -/

namespace TwoTapes.StagedDecoder

theorem quarterStage_coordinates {q : Nat} (hq : 0 < q) (k : Nat) :
    quarterStage q k / (4 * q) = k / q ∧ quarterStage q k % (4 * q) = k % q := by
  have hp : 0 < 4 * q := by omega
  have hr : k % q < 4 * q := Nat.lt_of_lt_of_le (Nat.mod_lt k hq) (by omega)
  constructor
  · rw [quarterStage, Nat.mul_comm (k / q) (4 * q), Nat.mul_add_div hp,
      Nat.div_eq_of_lt hr, Nat.add_zero]
  · rw [quarterStage, Nat.mul_add_mod', Nat.mod_eq_of_lt hr]

theorem quarterStage_inverse_rank {q j : Nat} (hq : 0 < q) (hj : j % (4 * q) < q) :
    quarterStage q (j / (4 * q) * q + j % (4 * q)) = j := by
  let rank := j / (4 * q) * q + j % (4 * q)
  have hd : rank / q = j / (4 * q) := by
    unfold rank
    rw [Nat.mul_comm (j / (4 * q)) q, Nat.mul_add_div hq, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hr : rank % q = j % (4 * q) := Nat.mul_add_mod_of_lt hj
  change rank / q * (4 * q) + rank % q = j
  rw [hd, hr]
  exact Nat.div_add_mod' j (4 * q)

theorem quarterStage_increasing {q a b : Nat} (hq : 0 < q) (h : a < b) :
    quarterStage q a < quarterStage q b := by
  have hdiv := Nat.div_le_div_right (c := q) (Nat.le_of_lt h)
  by_cases he : a / q = b / q
  · have ha := Nat.div_add_mod' a q
    have hb := Nat.div_add_mod' b q
    rw [he] at ha
    unfold quarterStage
    rw [he]
    omega
  · have hd : a / q < b / q := Nat.lt_of_le_of_ne hdiv he
    have hr : a % q < 4 * q := Nat.lt_of_lt_of_le (Nat.mod_lt a hq) (by omega)
    unfold quarterStage
    calc
      _ < (a / q + 1) * (4 * q) := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left hr _
      _ ≤ b / q * (4 * q) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hd)
      _ ≤ _ := Nat.le_add_right _ _

/-- Exact first-ν condition: no initial-quarter slot before the next rank
is skipped, and every listed slot also fits the first 4ν child stages
by selectedStage_in_window. -/
theorem selectedStage_exact_first {q : Nat} (hq : 0 < q) (ν j : Nat) :
    (j % (4 * q) < q ∧ j < quarterStage q ν) ↔
      ∃ k : Fin ν, selectedStage q ν k = j := by
  constructor
  · rintro ⟨hj, hnext⟩
    let rank := j / (4 * q) * q + j % (4 * q)
    have hEq : quarterStage q rank = j := quarterStage_inverse_rank hq hj
    have hlt : rank < ν := by
      by_cases hbad : rank < ν
      · exact hbad
      · exfalso
        have alt : ν = rank ∨ ν < rank := by omega
        rcases alt with he | ha
        · rw [he, hEq] at hnext
          exact Nat.lt_irrefl _ hnext
        · have hs := quarterStage_increasing hq ha
          rw [hEq] at hs
          omega
    exact ⟨⟨rank, hlt⟩, hEq⟩
  · rintro ⟨k, rfl⟩
    change quarterStage q k.val % (4 * q) < q ∧ quarterStage q k.val < quarterStage q ν
    rw [(quarterStage_coordinates hq k.val).2]
    exact ⟨Nat.mod_lt _ hq, quarterStage_increasing hq k.isLt⟩

/-- A selected stage in a child starting at a leaf boundary is a pop
on every store, for any valid finer leaf pop counts. -/
theorem sourceLeafCommand_selected_pop {κ q : Nat} (hq : 0 < q)
    (globalCounts : Nat → Fin κ → Nat) (hcounts : ∀ l, ValidLeafCounts (4 * q) (globalCounts l))
    (queryBase firstLeaf ν : Nat) (k : Fin ν) (i : Fin κ) :
    sourceLeafCommand globalCounts queryBase (4 * q)
      (queryBase + firstLeaf * (4 * q) + selectedStage q ν k) i = .pop := by
  let j := firstLeaf * (4 * q) + selectedStage q ν k
  have hsub :
      queryBase + firstLeaf * (4 * q) + selectedStage q ν k - queryBase = j := by
    dsimp [j]
    omega
  have hrem : j % (4 * q) = k.val % q := by
    unfold j selectedStage
    rw [Nat.mul_add_mod', (quarterStage_coordinates hq k.val).2]
  have hmin : q ≤ globalCounts (j / (4 * q)) i := by
    have h := (hcounts (j / (4 * q)) i).1
    rwa [Nat.mul_div_cancel_left q (by decide : 0 < 4)] at h
  unfold sourceLeafCommand leafSlotTuple
  rw [hsub, hrem]
  exact ite_eq_left (Nat.lt_of_lt_of_le (Nat.mod_lt k.val hq) hmin)

theorem paper_selected_window_lengths (ν : Nat) :
    (64 * ν) / 64 = ν ∧ (64 * ν) / 16 = 4 * ν := by
  constructor <;> omega

end TwoTapes.StagedDecoder
