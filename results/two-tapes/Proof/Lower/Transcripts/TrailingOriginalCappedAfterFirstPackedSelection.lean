module

public import TrailingOriginalLateBinaryDecoder
public import TrailingOriginalLateUniformAdviceReserve
import TrailingOriginalCappedAfterFirstSelectedGuesses
import TrailingOriginalCappedAfterFirstEndpointMask
import TrailingOriginalLateHeaderBudget

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.DecoderWindowCore

private theorem original_finite_after_first_patch_mask_transport
    {p κ : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (N T leaf leaves radius lo width : Nat)
    (frame : Fin p → Fin (3 * radius + 1) → Sym)
    (choices original : Finset (TrailingOriginalLocalWorkCell p (3 * radius + 1)))
    (same : choices = original)
    (values : {x : TrailingOriginalLocalWorkCell p (3 * radius + 1) // x ∈ original} → Sym)
    (control : Q) (heads : Fin p → Fin (3 * radius + 1)) (cursor : Fin (T + 1))
    (old : Option (StoreTuple κ))
    (input : Fin (trailingOriginalLateProfileSize N leaf leaves cursor.val radius) → Fin κ → Nat) :
    trailingOriginalFiniteAfterFirstChild M coins N T leaf leaves radius lo width frame choices
      (fun x => values ⟨x.val, same ▸ x.property⟩) control heads cursor old input =
    trailingOriginalFiniteAfterFirstChild M coins N T leaf leaves radius lo width frame original
      values control heads cursor old input := by
  subst choices
  rfl

private theorem original_packed_late_child_covered {b H N : Nat}
    (leaf T : Nat) (queryWidth : b ^ H * leaf = N) (covered : N + N ≤ T)
    (v : Parent b H) (j : Fin b) :
    parentStart b H leaf N v + j.val * childWidth b H leaf v.1 +
      childWidth b H leaf v.1 ≤ T := by
  let w := childWidth b H leaf v.1
  have level : b ^ v.1.val * (b * w) = N :=
    (exact_level_query_width b H leaf v.1).trans queryWidth
  have child : j.val * w + w ≤ b * w := by
    calc
      _ = (j.val + 1) * w := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ b * w := Nat.mul_le_mul_right w (Nat.succ_le_of_lt j.isLt)
  change (N + v.2.val * (b * w)) + j.val * w + w ≤ T
  calc
    _ = N + (v.2.val * (b * w) + (j.val * w + w)) := by ac_rfl
    _ ≤ N + (v.2.val * (b * w) + b * w) :=
      Nat.add_le_add_left (Nat.add_le_add_left child _) _
    _ = N + (v.2.val + 1) * (b * w) := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ N + b ^ v.1.val * (b * w) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt v.2.isLt)) _
    _ ≤ T := by rw [level]; exact covered

/-- An actual after-first cheap noncrossing hit yields one paid
original binary description and one paid advice for all logical
stores together. The description is indexed by the real parent
frame key, the guesses are the actual original selected replies,
and the decoder itself is fixed before the data or labels. This
only attaches the original Pop ranks; the triangular data windows
and finite rarity argument are separate. -/
theorem trailing_original_capped_after_first_matches_packed_selection
    {p κ N b H β c : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K q D den S leafExp : Nat)
    (words : Fin κ → Fin N → Bool) (global : Nat → Fin κ → Nat)
    (errorCap : Fin H → Nat) (initial : ReplayState p Q Sym)
    (hP : 0 < p) (hQ : 0 < q) (hD : 0 < D) (hDen : 0 < den) (zero : initial.header.ordinal = 0)
    (large : originalLateAdviceThreshold p κ c den ≤ S) (sourceSize : N = 2 ^ S)
    (extent : T < 4 * N) (dyadicRoof : D ≤ 2 * S) (arityRoof : D ≤ b)
    (leafSize : 4 * q = 2 ^ leafExp) (leafExponent : S / 2 ≤ leafExp)
    (leafDiv : 64 ∣ 4 * q) (population : ∀ l i, q ≤ global l i ∧ global l i ≤ 3 * q)
    (queryWidth : b ^ H * (4 * q) = N) (covered : N + N ≤ T)
    (v : Parent b H) (j : Fin b) (blank : Sym)
    (controlCode : Q → BitVec c) (symbolCode : Sym → BitVec β)
    (readControl : BitVec c → Option Q) (readSymbol : BitVec β → Option Sym)
    (controlInverse : ∀ x, readControl (controlCode x) = some x)
    (symbolInverse : ∀ x, readSymbol (symbolCode x) = some x)
    (hit : trailingOriginalCappedCheapNoncrossing M coins T K q D β den words global errorCap initial v j)
    (mode : trailingOriginalCappedConsultCase M coins T K q words global initial v j = some .afterFirst) :
    let source := paperBinaryStoreCommands N T words (sourceLeafCommand global N (4 * q))
    let width := childWidth b H (4 * q) v.1
    let root := parentStart b H (4 * q) N v
    let lo := root + j.val * width
    let radius := D * width
    ∃ (final : TrailingState p Q Sym (StoreTuple κ))
      (rows : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))),
      runTrailingToReply M source coins T K (trailingInitial initial) = some (final, rows) ∧
      ∃ (parent : TrailingState p Q Sym (StoreTuple κ))
        (past : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))) (key : Fin p → Fin (2 * b + 3)),
        runTrailingToReply M source coins root K (trailingInitial initial) = some (parent, past) ∧
        let origin (i : Fin p) := trailingOriginalStripLeft (b := b) radius (parent.work.header.heads i) (key i)
        let frame (i : Fin p) (k : Fin (3 * radius + 1)) :=
          (parent.work.tape (trailingOriginalAbsoluteStripCell origin (i, k))).getD blank
        let description := trailingOriginalWriteLateFrame symbolCode frame
        description.length ≤ (4 * p * β + κ + 4) * radius ∧
        trailingObservedGrossAccurateChild q words global errorCap rows v j ∧
        ∃ advice : List Bool, advice.length ≤ width / den ∧
          ∀ i : Fin κ, ∃ guess : Guess (width / 16) (width / 64),
            trailingOriginalLateBinaryDecoder M coins S N T q D (b ^ H) readControl readSymbol
              width i description advice = some guess ∧
            ∀ k : Fin (width / 64),
              (guess.offsets k).val = sourcePopRank (sourceLeafCommand global N (4 * q))
                i lo (selectedStage q (width / 64) k) ∧
              guess.proposed k = beforeQueryActualWholeTuples lo q (width / 64) rows k i := by
  intro source width root lo radius
  obtain ⟨final, rows, observed, parent, entry, _, past, _, _, _, key, heads,
    atParent, _, _, _, overlapPay, maskPay, _, decoded, replay, decoderRun, _, gross, guesses⟩ :=
    trailing_original_capped_after_first_same_run_selected_guesses M coins T K q D β den
      words global errorCap initial hQ hD zero leafDiv (fun l i => (population l i).1)
      queryWidth covered v j blank hit mode
  let leafRows := b ^ (H - (v.1.val + 1))
  let first := v.2.val * (b * leafRows) + j.val * leafRows
  let n := width / (4 * q)
  have leafPositive : 0 < 4 * q := by omega
  have bPositive : 0 < b := Nat.zero_lt_of_lt j.isLt
  have nEq : n = leafRows := by
    change (leafRows * (4 * q)) / (4 * q) = leafRows
    rw [Nat.mul_div_cancel _ leafPositive]
  have nPositive : 0 < n := nEq.symm ▸ Nat.pow_pos bPositive
  have widthEq : width = n * (4 * q) :=
    (show width = leafRows * (4 * q) from rfl).trans
      (congrArg (fun count : Nat => count * (4 * q)) nEq.symm)
  have radiusPositive : 0 < radius := by
    change 0 < D * width
    rw [widthEq]
    exact Nat.mul_pos hD (Nat.mul_pos nPositive leafPositive)
  have level : b ^ v.1.val * (b * width) = N :=
    (exact_level_query_width b H (4 * q) v.1).trans queryWidth
  have radiusFits : radius ≤ N := by
    calc
      radius ≤ b * width := Nat.mul_le_mul_right _ arityRoof
      _ = 1 * (b * width) := (Nat.one_mul _).symm
      _ ≤ b ^ v.1.val * (b * width) := Nat.mul_le_mul_right _ (Nat.pow_pos bPositive)
      _ = N := level
  have cutoff : lo + width ≤ T := original_packed_late_child_covered (4 * q) T queryWidth covered v j
  have scalePositive : 0 < S := by
    unfold originalLateAdviceThreshold at large
    have bound : 6 ≤ max 6 (25 * ((4 * den) *
        (originalFixedLateAdviceOverhead p κ c + (3 * p + 2) + 2 * κ))) := Nat.le_max_left _ _
    omega
  have widthBits : 2 ^ (S + 2) = 4 * N := by
    rw [show S + 2 = (S + 1) + 1 by omega, Nat.pow_succ, Nat.pow_succ, ← sourceSize]
    omega
  have popFits (l : Nat) (i : Fin κ) : global l i < 2 ^ (S + 2) := by
    have leafLe : 4 * q ≤ N := by
      rw [← queryWidth]
      calc
        _ = 1 * (4 * q) := (Nat.one_mul _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_pos bPositive)
    rw [widthBits]
    have maxPop := (population l i).2
    omega
  let origin (i : Fin p) := trailingOriginalStripLeft (b := b) radius (parent.work.header.heads i) (key i)
  let frame (i : Fin p) (k : Fin (3 * radius + 1)) :=
    (parent.work.tape (trailingOriginalAbsoluteStripCell origin (i, k))).getD blank
  let measured := trailingOriginalMeasuredVisits M source coins T K observed
  let paid := TwoTapes.LowerOverlap.siblingOverlap measured b H (4 * q) N v j
  let mask := trailingOriginalLocalOverlapMask (width := 3 * radius + 1) origin paid
  let values (x : {x : TrailingOriginalLocalWorkCell p (3 * radius + 1) // x ∈ mask}) :=
    (entry.work.tape (trailingOriginalAbsoluteStripCell origin x.val)).getD blank
  obtain ⟨intervals, sameMask⟩ :=
    trailing_original_capped_after_first_actual_mask_has_endpoint_wire
      (stripWidth := 3 * radius + 1) M coins T K q D β den words global errorCap initial
        zero queryWidth covered v j origin observed hit mode
  let cursor : Fin (T + 1) := ⟨min entry.cursor T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  let geometry : TrailingOriginalLateWireGeometry p T (3 * radius + 1) :=
    ⟨⟨lo, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) cutoff)⟩, cursor, heads, intervals⟩
  let packet : TrailingOriginalLateWireAdvice p κ N T (4 * q) (b ^ H) radius n Q Sym :=
    ⟨geometry, entry.work.header.control, entry.latch.map (fun x => x.symbol),
      fun x => values ⟨x.val, Eq.mp
        (congrArg (fun s : Finset (TrailingOriginalLocalWorkCell p (3 * radius + 1)) => x.val ∈ s)
          sameMask)
        (show x.val ∈ trailingOriginalEndpointPatchMask intervals from x.property)⟩,
      trailingOriginalLateProfile N (4 * q) (b ^ H) cursor.val radius global,
      trailingOriginalLateOutputRows first n global⟩
  have packetRun : trailingOriginalFiniteAfterFirstChild M coins N T (4 * q) (b ^ H) radius lo width
      frame (trailingOriginalEndpointPatchMask packet.geometry.intervals) packet.patch packet.control
      packet.geometry.heads packet.geometry.cursor packet.old packet.input = some (decoded, replay) :=
    (original_finite_after_first_patch_mask_transport M coins N T (4 * q) (b ^ H)
      radius lo width frame (trailingOriginalEndpointPatchMask intervals) mask sameMask values
        packet.control heads cursor packet.old packet.input).trans decoderRun
  let advice := trailingOriginalWriteLateAdvice (S + 2) controlCode symbolCode packet
  have geometryFits := trailing_original_late_header_fields_fit S N T radius lo width entry.cursor
    sourceSize scalePositive cutoff extent radiusFits
  have wireLength := trailing_original_late_advice_wire_length (S + 2) controlCode symbolCode packet
  have profileLength := trailing_original_late_two_pop_profiles_field_count κ (S + 2)
    N (4 * q) (b ^ H) cursor.val D n leafPositive
  rw [← widthEq] at profileLength
  let other := originalLateNonpatchAdviceBudget p κ c S D n
  have metadata := trailing_original_late_nonpatch_uniform_reserve p κ c den S D leafExp n
    nPositive dyadicRoof large leafExponent
  rw [← leafSize, ← widthEq] at metadata
  have otherPay : (4 * den) * other ≤ 3 * width := by
    exact Nat.le_trans metadata (by omega)
  have patchLimit : (trailingOriginalEndpointPatchMask intervals).card ≤ paid.card := by
    rw [sameMask]
    exact maskPay
  have encoded : advice.length ≤ β * (trailingOriginalEndpointPatchMask intervals).card + other := by
    change advice.length ≤ (3 * p + 2) * (S + 2) + c + (1 + 2 * κ) +
      (trailingOriginalEndpointPatchMask intervals).card * β +
      (trailingOriginalLateProfileSize N (4 * q) (b ^ H) cursor.val radius + n) * (κ * (S + 2))
      at wireLength
    have together :
        (trailingOriginalLateProfileSize N (4 * q) (b ^ H) cursor.val radius + n) * (κ * (S + 2)) ≤
          κ * (S + 2) * (2 + (D + 1) * n) := by
      rw [Nat.mul_comm]
      exact profileLength
    unfold other originalLateNonpatchAdviceBudget originalFixedLateAdviceOverhead
    rw [Nat.mul_comm β (trailingOriginalEndpointPatchMask intervals).card]
    omega
  have advicePaid : advice.length ≤ width / den := by
    apply (Nat.le_div_iff_mul_le hDen).2
    rw [Nat.mul_comm]
    exact trailing_original_late_total_advice_bound p β den width paid.card
      (trailingOriginalEndpointPatchMask intervals).card other advice.length hP patchLimit
        overlapPay otherPay encoded
  have descriptionPaid : (trailingOriginalWriteLateFrame symbolCode frame).length ≤
      (4 * p * β + κ + 4) * radius := by
    rw [trailing_original_late_frame_wire_length]
    exact trailing_original_late_parent_strip_description_bound p β κ radius radiusPositive
  refine ⟨final, rows, observed, parent, past, key, atParent, descriptionPaid, gross, advice, advicePaid, ?_⟩
  intro i
  obtain ⟨guess, isGuess, exactPayload⟩ := guesses i
  have isPacketGuess : trailingOriginalLateRelativeSelectedGuess width q lo n packet.output replay i =
      some guess := by
    change trailingOriginalLateRelativeSelectedGuess width q lo n
      (trailingOriginalLateOutputRows first n global) replay i = some guess
    rw [nEq]
    exact isGuess
  refine ⟨guess, ?_, exactPayload⟩
  exact trailing_original_late_binary_decoder_exact M coins S N T q D (b ^ H) width
    controlCode symbolCode readControl readSymbol controlInverse symbolInverse frame packet
    geometryFits.1 geometryFits.2.1 (fun i => geometryFits.2.2.1 (heads i))
    (fun i => ⟨geometryFits.2.2.2 (intervals i).low, geometryFits.2.2.2 (intervals i).high⟩)
    (fun r i => popFits ((cursor.val - N) / (4 * q) + r.val) i)
    (fun r i => popFits (first + r.val) i)
    packetRun i guess isPacketGuess

end TwoTapes.TrailingInput
