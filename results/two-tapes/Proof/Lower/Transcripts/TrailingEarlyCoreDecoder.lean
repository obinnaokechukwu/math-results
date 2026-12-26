module

public import TrailingEarlyReplyWire
public import TrailingEarlyLeafAdviceWire
public import TrailingEarlyLeafCoordinates
public import StagedSelectedOffsets
public import DecoderWindowCore

@[expose] public section

/-! Actual two-string decoder for the before-first finite window guess. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- The proposed value and offset come from separate sources. The wire
has the former; the local leaf count advice has reconstructed the latter. -/
def earlyCorePayload {κ : Nat} (q ν : Nat) (commands : Array (QueryTuple κ))
    (description : List Bool) (store : Fin κ) : Option (Fin ν → Fin (4 * ν) × Bool) :=
  let bitAt := fun rank => readEarlyReplyDescriptionBit κ ν description rank store
  if available : ∀ rank : Fin ν, (bitAt rank).isSome then
    some (fun rank =>
      (⟨selectedBitOffset q ν commands store rank,
        Nat.lt_of_le_of_lt (prefixPopCount_le commands store (selectedStage q ν rank))
          (selectedStage_in_window q ν rank)⟩,
        (bitAt rank).get (available rank)))
  else none

/-- Fixed public word/leaf widths, then m, a coordinate, and the two
literal bounded strings. There is no actual data word, candidate
start, absolute source address or unknown label input to this decoder. -/
def beforeQueryCoreDecoder {κ : Nat} (w q : Nat) : TwoTapes.DecoderWindowCore.Decoder κ :=
  fun m store description advice =>
    if width : 4 * (m / 64) = m / 16 then do
      let leaf ← readEarlyLeafAdvice (m / (4 * q)) w advice
      let commands ← decodeChildCommands 0 (4 * q) 0 m leaf
      let payload ← earlyCorePayload q (m / 64) commands description store
      let guess ← TwoTapes.DecoderWindowCore.checkPayload payload
      return TwoTapes.DecoderWindowCore.castGuessLength width guess
    else none

private theorem early_cast_guess_fields {l a v : Nat} (h : l = a)
    (g : TwoTapes.DecoderWindowCore.Guess l v) (k : Fin v) :
    (TwoTapes.DecoderWindowCore.castGuessLength h g).proposed k = g.proposed k ∧
      ((TwoTapes.DecoderWindowCore.castGuessLength h g).offsets k).val = (g.offsets k).val := by
  cases h
  exact ⟨rfl, rfl⟩

/-- On actual honest row advice and a packet supplying the original
selected reply bits, the core decoder yields those proposed bits
at precisely the original slice's advice-dependent pop offsets.
Injectivity is checked, not an input to the theorem. -/
theorem before_query_core_decodes_real_bits_and_offsets
    {κ : Nat} (w q m r queryBase firstLeaf : Nat) (hQuarter : 0 < q)
    (wholeLeaves : m = r * (4 * q)) (scale : m = 64 * (m / 64))
    (globalCounts : Nat → Fin κ → Nat) (valid : ∀ j, ValidLeafCounts (4 * q) (globalCounts j))
    (fits : ∀ (j : Fin r) (i : Fin κ), globalCounts (firstLeaf + j.val) i < 2 ^ w)
    (description : List Bool) (actualReplies : Fin (m / 64) → Fin κ → Bool)
    (readsRealReply : ∀ rank store,
      readEarlyReplyDescriptionBit κ (m / 64) description rank store =
        some (actualReplies rank store)) :
    let rows (j : Fin r) := globalCounts (firstLeaf + j.val)
    let advice := encodeEarlyLeafCounts w rows fits
    let originalCommands := (sourceCommandSlice (sourceLeafCommand globalCounts queryBase (4 * q))
      (queryBase + firstLeaf * (4 * q)) m).toArray
    ∀ store : Fin κ, ∃ guess : TwoTapes.DecoderWindowCore.Guess (m / 16) (m / 64),
      beforeQueryCoreDecoder w q m store description advice = some guess ∧
      ∀ rank, guess.proposed rank = actualReplies rank store ∧
        (guess.offsets rank).val = selectedBitOffset q (m / 64) originalCommands store rank := by
  intro rows advice originalCommands store
  let ν := m / 64
  have leafPos : 0 < 4 * q := Nat.mul_pos (by decide) hQuarter
  have rowCount : m / (4 * q) = r := by
    rw [wholeLeaves, Nat.mul_div_cancel _ leafPos]
  have width : 4 * (m / 64) = m / 16 := by
    calc
      _ = (64 * (m / 64)) / 16 := (paper_selected_window_lengths (m / 64)).2.symm
      _ = _ := congrArg (fun x : Nat => x / 16) scale.symm
  have fitsStages : 4 * ν ≤ m := by
    calc
      _ ≤ 64 * ν := Nat.mul_le_mul_right ν (by decide : 4 ≤ 64)
      _ = _ := scale.symm
  have parsed : readEarlyLeafAdvice (κ := κ) (m / (4 * q)) w advice =
      some ⟨0, Array.ofFn rows⟩ := by
    rw [rowCount]
    exact (early_leaf_count_advice_exact_wire w rows fits).2.2
  have realRow (j : Nat) (hj : j < m) :
      (Array.ofFn rows)[j / (4 * q)]? = some (globalCounts (firstLeaf + j / (4 * q))) := by
    have inRows : j / (4 * q) < r :=
      (Nat.div_lt_iff_lt_mul leafPos).mpr (by simpa only [← wholeLeaves] using hj)
    simp only [Array.getElem?_ofFn, dite_eq_left inRows] <;> rfl
  have decoded : decodeChildCommands 0 (4 * q) 0 m (⟨0, Array.ofFn rows⟩ : LeafPopAdvice κ) =
      some originalCommands :=
    early_local_leaf_advice_reconstructs_original_span globalCounts queryBase (4 * q)
      firstLeaf m (Array.ofFn rows) leafPos valid realRow
  have selectedPops (rank : Fin ν) (i : Fin κ) :
      popAt originalCommands i (selectedStage q ν rank) = true := by
    let j := selectedStage q ν rank
    have inside : j < m := Nat.lt_of_lt_of_le (selectedStage_in_window q ν rank) fitsStages
    have sought : originalCommands[j]? = some (sourceLeafCommand globalCounts queryBase (4 * q)
        (queryBase + firstLeaf * (4 * q) + j)) := by
      change ((sourceCommandSlice (sourceLeafCommand globalCounts queryBase (4 * q))
        (queryBase + firstLeaf * (4 * q)) m).toArray)[j]? = _
      rw [List.getElem?_toArray]
      exact sourceCommandSlice_get_index (sourceLeafCommand globalCounts queryBase (4 * q))
        (queryBase + firstLeaf * (4 * q)) m j inside
    have pop : sourceLeafCommand globalCounts queryBase (4 * q)
        (queryBase + firstLeaf * (4 * q) + j) i = .pop :=
      sourceLeafCommand_selected_pop hQuarter globalCounts valid queryBase firstLeaf ν rank i
    change popAt originalCommands i j = true
    simp [popAt, sought, pop]
  let bitAt := fun rank : Fin ν => readEarlyReplyDescriptionBit κ ν description rank store
  have received : ∀ rank : Fin ν, (bitAt rank).isSome := by
    intro rank
    have actual : bitAt rank = some (actualReplies rank store) := readsRealReply rank store
    rw [actual] <;> rfl
  let payload (rank : Fin ν) : Fin (4 * ν) × Bool :=
    (⟨selectedBitOffset q ν originalCommands store rank,
      Nat.lt_of_le_of_lt (prefixPopCount_le originalCommands store (selectedStage q ν rank))
        (selectedStage_in_window q ν rank)⟩, (bitAt rank).get (received rank))
  have readPayload : earlyCorePayload q ν originalCommands description store = some payload := by
    change (if h : ∀ rank : Fin ν, (bitAt rank).isSome then
      some (fun rank =>
        (⟨selectedBitOffset q ν originalCommands store rank,
          Nat.lt_of_le_of_lt (prefixPopCount_le originalCommands store (selectedStage q ν rank))
            (selectedStage_in_window q ν rank)⟩, (bitAt rank).get (h rank)))
      else none) = some payload
    rw [dite_eq_left received]
  obtain ⟨offsets, insertive, sharesValue⟩ :=
    selected_offsets_inject_into_window hQuarter originalCommands store (fun rank : Fin ν =>
      selectedPops rank store)
  have exactOffset (rank : Fin ν) : (payload rank).1 = offsets rank :=
    Fin.ext (sharesValue rank).symm
  have distinct : Function.Injective (fun rank : Fin ν => (payload rank).1) := by
    intro j k same
    exact insertive ((exactOffset j).symm.trans (same.trans (exactOffset k)))
  let built := TwoTapes.DecoderWindowCore.guessOfPayload payload distinct
  let guess := TwoTapes.DecoderWindowCore.castGuessLength width built
  have checked : TwoTapes.DecoderWindowCore.checkPayload payload = some built :=
    TwoTapes.DecoderWindowCore.check_payload_honest payload distinct
  have output : beforeQueryCoreDecoder w q m store description advice = some guess := by
    simp [beforeQueryCoreDecoder, width, parsed, decoded, guess]
    have normalized : earlyCorePayload q (m / 64) originalCommands description store = some payload :=
      readPayload
    rw [normalized] <;> simp only [Option.bind_some, checked] <;> rfl
  refine ⟨guess, output, ?_⟩
  intro rank
  have unchanged := early_cast_guess_fields width built rank
  have bit : (payload rank).2 = actualReplies rank store :=
    Option.get_of_eq_some (received rank) (readsRealReply rank store)
  exact ⟨unchanged.1.trans bit, unchanged.2⟩

end TwoTapes.TrailingInput
