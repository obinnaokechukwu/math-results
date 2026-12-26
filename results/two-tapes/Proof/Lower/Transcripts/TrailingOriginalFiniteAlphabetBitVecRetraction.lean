module

public import Mathlib.Data.Fintype.EquivFin
public import Init.Data.BitVec.Lemmas

@[expose] public section

namespace TwoTapes.TrailingInput

/-- Finite alphabets have a fixed-width code with an actual left inverse.
The width is chosen once, independently of the input word or its time. -/
theorem original_finite_alphabet_has_bitvec_retraction (α : Type) [Finite α] :
    ∃ w : Nat, ∃ code : α → BitVec w, ∃ read : BitVec w → Option α,
      ∀ x, read (code x) = some x := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let n := Fintype.card α
  let E : α ≃ Fin n := Fintype.equivFin α
  let code (x : α) : BitVec n := BitVec.ofNat n (E x).val
  let read (x : BitVec n) : Option α :=
    if h : x.toNat < n then some (E.symm ⟨x.toNat,h⟩) else none
  refine ⟨n,code,read,?_⟩
  intro x
  have bound : (E x).val < 2 ^ n :=
    (E x).isLt.trans (Nat.lt_two_pow_self (n := n))
  have readNat : (code x).toNat = (E x).val := by
    change (BitVec.ofNat n (E x).val).toNat = (E x).val
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have h : (code x).toNat < n := by
    rw [readNat]
    exact (E x).isLt
  have finEq : (⟨(code x).toNat,h⟩ : Fin n) = E x := Fin.ext readNat
  change (if h' : (code x).toNat < n then
    some (E.symm ⟨(code x).toNat,h'⟩) else none) = some x
  rw [dite_eq_left h,finEq,Equiv.symm_apply_apply]

end TwoTapes.TrailingInput
