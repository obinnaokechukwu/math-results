module

public import DecoderWindowCore
public import WindowListCombinatorialStatement

@[expose] public section

/-! Exact Mathlib-side adapter for the small shared decoder interface. -/

namespace TwoTapes.WindowList

def unpackCoreBits {budget : Nat} (z : BoundedWord budget) : List Bool :=
  List.ofFn z.2

def packCoreBits {budget : Nat} (bits : List Bool) (h : bits.length ≤ budget) : BoundedWord budget :=
  ⟨⟨bits.length, Nat.lt_succ_of_le h⟩, fun j => bits[j.val]'j.isLt⟩

def coreGuessToFinite {l v : Nat} (g : DecoderWindowCore.Guess l v) : Guess l v :=
  ⟨⟨g.offsets, g.distinct⟩, g.proposed⟩

/-- Only the already neutral literal-string decoder is called. Proposed
word data and window starts are not inputs of this finite decoder. -/
def finiteDecoderFromCore {κ : Nat} {scales : Finset Nat}
    (cut : Cutoffs scales) (decode : DecoderWindowCore.Decoder κ) : FiniteDecoder κ cut :=
  fun m i W advice =>
    (decode m.val i (unpackCoreBits W) (unpackCoreBits advice)).map coreGuessToFinite

theorem unpack_pack_core_bits {budget : Nat} (bits : List Bool) (h : bits.length ≤ budget) :
    unpackCoreBits (packCoreBits bits h) = bits := List.ofFn_getElem

theorem unpack_core_bits_bounded {budget : Nat} (z : BoundedWord budget) :
    (unpackCoreBits z).length ≤ budget := by
  change (List.ofFn z.2).length ≤ budget
  rw [List.length_ofFn]
  exact Nat.le_of_lt_succ z.1.isLt

theorem core_window_bit_equals_actual_window {N l : Nat}
    (word : Bits N) (a : WindowStart N l) (off : Fin l) :
    DecoderWindowCore.wordWindowBit (List.ofFn word) a.val.val off = window a word off := by
  have hIndex : a.val.val + off.val < N := (a.addr off).isLt
  unfold DecoderWindowCore.wordWindowBit window
  rw [List.getElem?_ofFn, dite_eq_left hIndex]
  rfl

/-- The literal Finset recurrence is already available from public
WindowBits dependencies; it does not need the separate interval-finset
module reached through Mathlib.Data.Fintype.Fin. -/
private theorem core_card_filter_fin_succ {n : Nat} (p : Fin (n + 1) → Prop)
    [DecidablePred p] :
    (Finset.univ.filter p).card = (if p 0 then 1 else 0) +
      (Finset.univ.filter (fun i : Fin n => p i.succ)).card := by
  have hSplit :
      (Finset.univ.filter p).card =
        if p 0 then (Finset.univ.filter (fun i : Fin n => p i.succ)).card + 1
        else (Finset.univ.filter (fun i : Fin n => p i.succ)).card := by
    rw [Fin.univ_succ, Finset.filter_cons, apply_ite Finset.card, Finset.card_cons,
      Finset.filter_map, Finset.card_map]
    rfl
  rw [hSplit]
  by_cases h : p 0
  · simp only [ite_eq_left h]
    exact Nat.add_comm _ _
  · simp only [ite_eq_right h, Nat.zero_add]

theorem core_disagreements_equals_finite {N l v : Nat} (g : DecoderWindowCore.Guess l v)
    (word : Bits N) (a : WindowStart N l) :
    DecoderWindowCore.disagreements g (List.ofFn word) a.val.val =
      (coreGuessToFinite g).disagreements (window a word) := by
  have hCount {n : Nat} (got wanted : Fin n → Bool) :
      (List.ofFn fun k => if got k = wanted k then 0 else 1).sum =
        (Finset.univ.filter fun k : Fin n => got k ≠ wanted k).card := by
    induction n with
    | zero => simp [List.ofFn_zero]
    | succ n ih =>
      rw [List.ofFn_succ, List.sum_cons, core_card_filter_fin_succ]
      have hs := ih (fun k => got k.succ) (fun k => wanted k.succ)
      rw [hs]
      by_cases h : got 0 = wanted 0 <;> simp [h]
  unfold DecoderWindowCore.disagreements
  simp only [core_window_bit_equals_actual_window]
  exact hCount g.proposed (fun k => window a word (g.offsets k))

/-- Exact equality of match membership on a legitimate full window.
Both directions preserve the chosen advice and its actual offset
embedding; the finite list is not an independent oracle. -/
theorem core_matches_iff_finite_accepts {κ N : Nat} {scales : Finset Nat}
    (cut : Cutoffs scales) (decode : DecoderWindowCore.Decoder κ)
    (m : ↥scales) (i : Fin κ) (W : BoundedWord (cut.desc m))
    (word : Bits N) (a : WindowStart N (m.val / 16)) :
    DecoderWindowCore.coreMatchesWindow decode m.val i (unpackCoreBits W)
      (cut.desc m) (cut.advice m) (cut.errors m) (List.ofFn word) a.val.val ↔
    acceptsWindow (finiteDecoderFromCore cut decode) m i W (window a word) := by
  constructor
  · rintro ⟨_, _, _, advice, g, hLen, hDecoder, hMismatch⟩
    refine ⟨packCoreBits advice hLen, coreGuessToFinite g, ?_, ?_⟩
    · simp [finiteDecoderFromCore, unpack_pack_core_bits, hDecoder]
    · rw [← core_disagreements_equals_finite]
      exact hMismatch
  · rintro ⟨advice, g, hDecoder, hMismatch⟩
    have hStart : a.val.val < (List.ofFn word).length := by
      simpa only [List.length_ofFn] using a.val.isLt
    have hWin : a.val.val + m.val / 16 ≤ (List.ofFn word).length := by
      simpa only [List.length_ofFn] using a.property
    refine ⟨unpack_core_bits_bounded W, hStart, hWin, unpackCoreBits advice, ?_⟩
    cases hCore : decode m.val i (unpackCoreBits W) (unpackCoreBits advice) with
    | none => simp [finiteDecoderFromCore, hCore] at hDecoder
    | some g0 =>
      have hG : coreGuessToFinite g0 = g := Option.some.inj (by
        simpa only [finiteDecoderFromCore, hCore, Option.map_some] using hDecoder)
      refine ⟨g0, unpack_core_bits_bounded advice, rfl, ?_⟩
      rw [core_disagreements_equals_finite, hG]
      exact hMismatch

end TwoTapes.WindowList
