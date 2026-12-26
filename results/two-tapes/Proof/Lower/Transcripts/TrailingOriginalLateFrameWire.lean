module

public import TrailingOriginalLateNaturalFieldWire

@[expose] public section

namespace TwoTapes.TrailingInput

/-- The elaborated Option do-notation uses the Monad bind projection. -/
theorem trailing_original_option_monad_bind_some {α β : Type} (x : α) (f : α → Option β) :
    ((some x : Option α) >>= f) = f x := rfl

/-- Convert a family of parsed symbols to a real family only when
every indexed symbol is present. There is no fallback work symbol. -/
noncomputable def trailingOriginalRequireSymbols {ι α : Type} (parsed : ι → Option α) :
    Option (ι → α) := by
  classical
  exact if ok : ∀ i, (parsed i).isSome = true then some (fun i => (parsed i).get (ok i))
    else none

/-- The actual late parent description is the one false mode bit and
the finite ordered work strip. The original early mode uses true. -/
def trailingOriginalWriteLateFrame {p width β : Nat} {Sym : Type}
    (code : Sym → BitVec β) (frame : Fin p → Fin width → Sym) : List Bool :=
  false :: trailingOriginalWriteNatRows β width (fun i j => (code (frame i j)).toNat)

noncomputable def trailingOriginalReadLateFrame {β : Nat} {Sym : Type}
    (p width : Nat) (read : BitVec β → Option Sym) (description : List Bool) :
    Option (Fin p → Fin width → Sym) :=
  match description with
  | false :: bits => do
    let (matrix, suffix) ← trailingOriginalReadNatRows β width p bits
    match suffix with
    | [] => do
      let get ← trailingOriginalRequireSymbols
        (fun c : Fin p × Fin width => read (BitVec.ofNat β (matrix c.1 c.2)))
      return fun i j => get (i, j)
    | _ :: _ => none
  | _ => none

theorem trailing_original_require_symbols_exact {ι α : Type} (parsed : ι → Option α) (value : ι → α)
    (found : ∀ i, parsed i = some (value i)) :
    trailingOriginalRequireSymbols parsed = some value := by
  have valid (i : ι) : (parsed i).isSome = true := by simpa only [found i] using (Option.isSome_some (a := value i))
  rw [trailingOriginalRequireSymbols, dite_eq_left valid]
  apply congrArg some
  funext i
  exact Option.get_of_eq_some (valid i) (found i)

theorem trailing_original_late_frame_wire_length {p width β : Nat} {Sym : Type}
    (code : Sym → BitVec β) (frame : Fin p → Fin width → Sym) :
    (trailingOriginalWriteLateFrame code frame).length = 1 + p * width * β := by
  simp only [trailingOriginalWriteLateFrame, List.length_cons, trailing_original_nat_rows_bit_length,
    Nat.mul_assoc]
  omega

theorem trailing_original_late_frame_wire_roundtrip {p width β : Nat} {Sym : Type}
    (code : Sym → BitVec β) (read : BitVec β → Option Sym) (inverse : ∀ x, read (code x) = some x)
    (frame : Fin p → Fin width → Sym) :
    trailingOriginalReadLateFrame p width read (trailingOriginalWriteLateFrame code frame) = some frame := by
  let ords (i : Fin p) (j : Fin width) := (code (frame i j)).toNat
  have fits (i : Fin p) (j : Fin width) : ords i j < 2 ^ β := (code (frame i j)).isLt
  have parsed : trailingOriginalReadNatRows β width p (trailingOriginalWriteNatRows β width ords) =
      some (ords, []) := by
    simpa only [List.append_nil] using trailing_original_nat_rows_wire_roundtrip β width ords fits []
  have exactCode (i : Fin p) (j : Fin width) :
      BitVec.ofNat β (ords i j) = code (frame i j) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (fits i j)]
  have each (c : Fin p × Fin width) :
      read (BitVec.ofNat β (ords c.1 c.2)) = some (frame c.1 c.2) := by
    rw [exactCode, inverse]
  have all := trailing_original_require_symbols_exact
    (fun c : Fin p × Fin width => read (BitVec.ofNat β (ords c.1 c.2)))
    (fun c => frame c.1 c.2) each
  change (do
    let (matrix, suffix) ← trailingOriginalReadNatRows β width p (trailingOriginalWriteNatRows β width ords)
    match suffix with
    | [] => do
      let get ← trailingOriginalRequireSymbols
        (fun c : Fin p × Fin width => read (BitVec.ofNat β (matrix c.1 c.2)))
      return fun i j => get (i, j)
    | _ :: _ => none) = some frame
  rw [parsed]
  change (do
    let get ← trailingOriginalRequireSymbols
      (fun c : Fin p × Fin width => read (BitVec.ofNat β (ords c.1 c.2)))
    return fun i j => get (i, j)) = some frame
  rw [all]
  change some (fun i j => frame i j) = some frame
  rfl

end TwoTapes.TrailingInput
