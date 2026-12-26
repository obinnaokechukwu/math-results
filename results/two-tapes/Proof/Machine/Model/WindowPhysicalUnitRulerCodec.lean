module

public import TwoTapes.Physical

@[expose] public section

namespace TwoTapes.Physical.WindowReturnTransfer.CounterFallback

abbrev UnitRulerB (b : Nat) := b*4

/-- Separate low/high endpoint bits; tag 3 has both bits. The old
B word, including any separately packed counter, is held below it. -/
def unitRulerPack {b : Nat} (positive : 0<b) (old : Fin b) (bits : Fin 4) : Fin (UnitRulerB b) :=
  ⟨(old.val+b*bits.val)%(b*4),Nat.mod_lt _ (Nat.mul_pos positive (Nat.succ_pos 3))⟩

def unitRulerOld {b : Nat} (positive : 0<b) (word : Fin (UnitRulerB b)) : Fin b :=
  ⟨word.val%b,Nat.mod_lt _ positive⟩

def unitRulerBits {b : Nat} (word : Fin (UnitRulerB b)) : Fin 4 :=
  Fin.ofNat 4 (word.val/b)

theorem unitRulerPackFields {b : Nat} (positive : 0<b) (old : Fin b) (bits : Fin 4) :
    unitRulerOld positive (unitRulerPack positive old bits)=old ∧
    unitRulerBits (unitRulerPack positive old bits)=bits := by
  have fits : old.val+b*bits.val<b*4 := calc
    old.val+b*bits.val < b+b*bits.val := Nat.add_lt_add_right old.isLt _
    _ = b*(bits.val+1) := (Nat.add_comm _ _).trans (Nat.mul_succ _ _).symm
    _ ≤ b*4 := Nat.mul_le_mul_left _ bits.isLt
  have value : (unitRulerPack positive old bits).val=old.val+b*bits.val :=
    Nat.mod_eq_of_lt fits
  constructor
  · apply Fin.ext
    change (unitRulerPack positive old bits).val%b=old.val
    rw [value,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt old.isLt]
  · apply Fin.ext
    change (unitRulerPack positive old bits).val/b%4=bits.val
    rw [value,Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt old.isLt,Nat.zero_add,
      Nat.mod_eq_of_lt bits.isLt]

end TwoTapes.Physical.WindowReturnTransfer.CounterFallback
