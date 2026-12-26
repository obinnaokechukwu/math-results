module

public import FairRationalCutCore

@[expose] public section

namespace FairRationalCut

/-- A machine's fixed positive rational advantage chooses one fixed
reciprocal dyadic sub-advantage, independently of the horizon. -/
abbrev originalPaperConfidenceExponent (advDen : Nat) : Nat := advDen + 3

theorem original_paper_mkRat_le_of_cross (w c a d : Nat)
    (hc : 0 < c) (hd : 0 < d) (cross : w*d ≤ c*a) :
    mkRat w c ≤ mkRat a d := by
  apply Rat.not_lt.mp
  intro wrong
  rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div] at wrong
  change (a : Rat)/(d : Rat) < (w : Rat)/(c : Rat) at wrong
  have moved := (Rat.lt_div_iff (Rat.natCast_lt_natCast.mpr hc)).mp wrong
  have eq : ((a : Rat)/(d : Rat))*(c : Rat) = ((a*c : Nat) : Rat)/(d : Rat) := by
    simp only [Rat.div_def, Rat.natCast_mul]
    rw [Rat.mul_assoc, Rat.mul_comm ((d : Rat)⁻¹) (c : Rat), ← Rat.mul_assoc]
  rw [eq] at moved
  have impossible := (Rat.div_lt_iff (Rat.natCast_lt_natCast.mpr hd)).mp moved
  have bad : a*c < w*d := Rat.natCast_lt_natCast.mp (by
    rw [Rat.natCast_mul w d]
    exact impossible)
  exact (Nat.not_lt.mpr (by simpa only [Nat.mul_comm c a] using cross)) bad

/-- Strict native rational comparison of the actual integer numerator
and denominator, keeping the natural casts explicit. -/
theorem original_paper_mkRat_lt_of_cross (w c a d : Nat)
    (hc : 0 < c) (hd : 0 < d) (cross : w * d < a * c) :
    mkRat w c < mkRat a d := by
  rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div]
  change (w : Rat) / (c : Rat) < (a : Rat) / (d : Rat)
  apply (Rat.div_lt_iff (Rat.natCast_lt_natCast.mpr hc)).mpr
  have eq : ((a : Rat) / (d : Rat)) * (c : Rat) = ((a * c : Nat) : Rat) / (d : Rat) := by
    simp only [Rat.div_def, Rat.natCast_mul]
    rw [Rat.mul_assoc, Rat.mul_comm ((d : Rat)⁻¹) (c : Rat), ← Rat.mul_assoc]
  rw [eq]
  apply (Rat.lt_div_iff (Rat.natCast_lt_natCast.mpr hd)).mpr
  calc
    (w : Rat) * (d : Rat) = ((w * d : Nat) : Rat) := (Rat.natCast_mul w d).symm
    _ < ((a * c : Nat) : Rat) := Rat.natCast_lt_natCast.mpr cross

/-- The exact dyadic success threshold used by the checked original row
is no greater than the true rational advantage. -/
theorem original_paper_dyadic_confidence_below (advNum advDen : Nat)
    (numPos : 0 < advNum) (denPos : 0 < advDen) :
    let G : Nat := 2 ^ originalPaperConfidenceExponent advDen
    mkRat (G + 2 : Nat) (2 * G) ≤ mkRat (advDen + 2 * advNum : Nat) (2 * advDen) := by
  intro G
  have gpow : originalPaperConfidenceExponent advDen < G :=
    Nat.lt_pow_self (n := originalPaperConfidenceExponent advDen) (a := 2) Nat.one_lt_two
  have d_le_G : advDen ≤ G :=
    Nat.le_trans (Nat.le_add_right _ 3) (Nat.le_of_lt gpow)
  have after : G ≤ advNum * G := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right G numPos
  have pos : 0 < G := Nat.pow_pos (by decide)
  apply original_paper_mkRat_le_of_cross _ _ _ _
    (Nat.mul_pos (by decide : 0 < 2) pos) (Nat.mul_pos (by decide : 0 < 2) denPos)
  calc
    (G + 2) * (2 * advDen) = G * (2 * advDen) + (2 * 2) * advDen := by
      rw [Nat.add_mul]
      ac_rfl
    _ ≤ G * (2 * advDen) + (2 * 2) * (advNum * G) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left (2 * 2) (Nat.le_trans d_le_G after)) _
    _ = (2 * G) * (advDen + 2 * advNum) := by
      rw [Nat.mul_add]
      ac_rfl

/-- Every strict chronological correctness request is below the real
whole-reply success promise. -/
theorem original_paper_test_below_advantage (advNum advDen num den : Nat)
    (numPos : 0 < advNum) (denPos : 0 < advDen) (testPos : 0 < den)
    (below : num * (2 * 2 ^ originalPaperConfidenceExponent advDen) <
      (2 ^ originalPaperConfidenceExponent advDen + 2) * den) :
    mkRat num den < mkRat (advDen + 2 * advNum : Nat) (2 * advDen) := by
  let G : Nat := 2 ^ originalPaperConfidenceExponent advDen
  have gpos : 0 < G := Nat.pow_pos (by decide)
  have lit : mkRat num den < mkRat (G + 2 : Nat) (2 * G) :=
    original_paper_mkRat_lt_of_cross _ _ _ _ testPos (Nat.mul_pos (by decide : 0 < 2) gpos) below
  exact Rat.not_le.mp (fun bad =>
    (Rat.not_le.mpr lit) (Rat.le_trans (original_paper_dyadic_confidence_below advNum advDen numPos denPos) bad))

/-- An integral rectangular weight bounds its normalized debit ratio
from above when the charge coefficient is positive. -/
theorem original_paper_mkRat_le_weight (w C : Nat) (cpos : 0 < C) :
    mkRat w C ≤ (w : Rat) := by
  apply Rat.not_lt.mp
  intro denied
  rw [Rat.mkRat_eq_div] at denied
  change (w : Rat) < (w : Rat) / (C : Rat) at denied
  have ht := (Rat.lt_div_iff (Rat.natCast_lt_natCast.mpr cpos)).mp denied
  have hstrict : w * C < w := Rat.natCast_lt_natCast.mp (by
    rw [Rat.natCast_mul w C]
    exact ht)
  have held : w ≤ w * C := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left w cpos
  exact (Nat.not_lt_of_ge held) hstrict

/-- If one authentic input cost is not bounded by this natural cut,
every smaller rational already lies below its cost. No assumption that
the cost is finite, and no measurement addition, is used. -/
theorem original_paper_lower_below_of_not_cut_upper (A : Cut) (w : Nat)
    (notUpper : ¬ A ≤ ofRat (w : Rat) Rat.natCast_nonneg) (t : Rat) (ht : t < (w : Rat)) :
    A.lower t := by
  apply Classical.byContradiction
  intro absent
  apply notUpper
  intro r hr
  change r < (w : Rat)
  apply Rat.not_le.mp
  intro hw
  exact absent (A.down (Rat.le_trans (Rat.le_of_lt ht) hw) hr)

end FairRationalCut
