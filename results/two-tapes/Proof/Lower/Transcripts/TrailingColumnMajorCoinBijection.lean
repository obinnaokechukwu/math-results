module

public import TrailingColumnMajorCoinPrefix

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

def columnMajorIndex {cut K : Nat} (stage : Fin cut) (offset : Fin K) : Fin (cut*K) :=
  ⟨offset.val*cut+stage.val, trailing_column_major_coord_lt stage.isLt offset.isLt⟩

def columnMajorStage {cut K : Nat} (hcut : 0 < cut) (i : Fin (cut*K)) : Fin cut :=
  ⟨i.val % cut, Nat.mod_lt _ hcut⟩

def columnMajorOffset {cut K : Nat} (hcut : 0 < cut) (i : Fin (cut*K)) : Fin K :=
  ⟨i.val / cut, (Nat.div_lt_iff_lt_mul hcut).mpr
    (by simpa only [Nat.mul_comm cut K] using i.isLt)⟩

theorem columnMajorStage_index {cut K : Nat} (hcut : 0 < cut)
    (stage : Fin cut) (offset : Fin K) :
    columnMajorStage hcut (columnMajorIndex stage offset) = stage := by
  apply Fin.ext
  exact Nat.mul_add_mod_of_lt stage.isLt

theorem columnMajorOffset_index {cut K : Nat} (hcut : 0 < cut)
    (stage : Fin cut) (offset : Fin K) :
    columnMajorOffset hcut (columnMajorIndex stage offset) = offset := by
  apply Fin.ext
  change (offset.val * cut + stage.val) / cut = offset.val
  rw [Nat.mul_comm offset.val cut, Nat.mul_add_div hcut,
    Nat.div_eq_of_lt stage.isLt, Nat.add_zero]

theorem columnMajorIndex_unindex {cut K : Nat} (hcut : 0 < cut) (i : Fin (cut*K)) :
    columnMajorIndex (columnMajorStage hcut i) (columnMajorOffset hcut i) = i := by
  apply Fin.ext
  change i.val / cut * cut + i.val % cut = i.val
  rw [Nat.add_comm]
  exact Nat.mod_add_div' _ _

def columnMajorFlatten {cut K : Nat} (hcut : 0 < cut)
    (box : FiniteCoinBox cut K) (i : Fin (cut*K)) : Bool :=
  box (columnMajorStage hcut i) (columnMajorOffset hcut i)

def columnMajorUnflatten {cut K : Nat} (bits : Fin (cut*K) → Bool) :
    FiniteCoinBox cut K :=
  fun stage offset => bits (columnMajorIndex stage offset)

theorem columnMajor_box_roundtrip {cut K : Nat}
    (hcut : 0 < cut) (box : FiniteCoinBox cut K) :
    columnMajorUnflatten (columnMajorFlatten hcut box) = box := by
  funext stage offset
  unfold columnMajorUnflatten columnMajorFlatten
  rw [columnMajorStage_index, columnMajorOffset_index]

theorem columnMajor_bits_roundtrip {cut K : Nat}
    (hcut : 0 < cut) (bits : Fin (cut*K) → Bool) :
    columnMajorFlatten hcut (columnMajorUnflatten bits) = bits := by
  funext i
  unfold columnMajorFlatten columnMajorUnflatten
  rw [columnMajorIndex_unindex]

/-- Reading the reconstructed prefix gives exactly the named rectangular
bit whenever the coordinate is on the actual supplied finite box. -/
theorem columnMajor_prefix_is_same_box {cut K : Nat} (hcut : 0 < cut)
    (box : FiniteCoinBox cut K) :
    coinBoxAgreement cut K (trailingColumnMajorPrefix cut K (columnMajorFlatten hcut box))
      (extendCoinBox box) := by
  intro o j ho hj
  have ix := trailing_column_major_coord_lt ho hj
  have read := congrFun (congrFun (columnMajor_box_roundtrip hcut box) ⟨o,ho⟩) ⟨j,hj⟩
  change columnMajorFlatten hcut box (columnMajorIndex (⟨o,ho⟩ : Fin cut)
    (⟨j,hj⟩ : Fin K)) = box ⟨o,ho⟩ ⟨j,hj⟩ at read
  have index : columnMajorIndex (⟨o,ho⟩ : Fin cut) (⟨j,hj⟩ : Fin K) =
      (⟨j * cut + o, ix⟩ : Fin (cut*K)) := by
    apply Fin.ext
    rfl
  rw [index] at read
  simpa only [trailingColumnMajorPrefix, extendCoinBox, dite_eq_left ix, dite_eq_left ho, dite_eq_left hj]
    using read

end TwoTapes.TrailingInput
