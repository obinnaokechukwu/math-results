module

public import WindowTexFirstChildHeaderAbiField
public import WindowUnaryBFieldProtectedLift

@[expose] public section

namespace TwoTapes.Physical.Preparation

open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Separate token-present digit and two endpoint bits, outside the
entire original packed B word. The prior controller can be lifted
through the existing conservative packed-B projection twice. -/
abbrev TexChildHeaderAlphabet (b : Nat) := UnitRulerB (UnitRulerB b)

theorem texHeaderBasePositive (b : Nat) (hb : 0<b) : 0<UnitRulerB b :=
  Nat.mul_pos hb (by decide)

def texHeaderBody {b : Nat} (hb : 0<b) (w : Fin (TexChildHeaderAlphabet b)) : Fin b :=
  unitRulerOld hb (unitRulerOld (texHeaderBasePositive b hb) w)

def texHeaderFlags {b : Nat} (hb : 0<b) (w : Fin (TexChildHeaderAlphabet b)) : Fin 4 :=
  unitRulerBits (unitRulerOld (texHeaderBasePositive b hb) w)

def texHeaderPut {b : Nat} (hb : 0<b) (w : Fin (TexChildHeaderAlphabet b)) (f l : Bool) :
    Fin (TexChildHeaderAlphabet b) :=
  unitRulerPack (texHeaderBasePositive b hb)
    (unitRulerPack hb (texHeaderBody hb w) (rulerTwoBits f l)) (1 : Fin 4)

def texChildHeaderPackedWriter {b : Nat} (hb : 0<b) : TexChildHeaderWriter (TexChildHeaderAlphabet b) b where
  preserved := texHeaderBody hb
  token := fun w => decide (unitRulerBits w=(1 : Fin 4))
  first := fun w => rulerLowBit (texHeaderFlags hb w)
  last := fun w => rulerHighBit (texHeaderFlags hb w)
  put := texHeaderPut hb
  exact := by
    intro w f l
    have outer := unitRulerPackFields (texHeaderBasePositive b hb)
      (unitRulerPack hb (texHeaderBody hb w) (rulerTwoBits f l)) (1 : Fin 4)
    have inner := unitRulerPackFields hb (texHeaderBody hb w) (rulerTwoBits f l)
    have flags := rulerTwoBitsRead f l
    refine ⟨?_,?_,?_,?_⟩
    · rw [show unitRulerBits (texHeaderPut hb w f l)=(1 : Fin 4) from outer.2]
      decide
    · change rulerLowBit (unitRulerBits (unitRulerOld (texHeaderBasePositive b hb) (texHeaderPut hb w f l)))=f
      rw [show unitRulerOld (texHeaderBasePositive b hb) (texHeaderPut hb w f l)=
        unitRulerPack hb (texHeaderBody hb w) (rulerTwoBits f l) from outer.1,inner.2]
      exact flags.1
    · change rulerHighBit (unitRulerBits (unitRulerOld (texHeaderBasePositive b hb) (texHeaderPut hb w f l)))=l
      rw [show unitRulerOld (texHeaderBasePositive b hb) (texHeaderPut hb w f l)=
        unitRulerPack hb (texHeaderBody hb w) (rulerTwoBits f l) from outer.1,inner.2]
      exact flags.2
    · change unitRulerOld hb (unitRulerOld (texHeaderBasePositive b hb) (texHeaderPut hb w f l))=_
      rw [show unitRulerOld (texHeaderBasePositive b hb) (texHeaderPut hb w f l)=
        unitRulerPack hb (texHeaderBody hb w) (rulerTwoBits f l) from outer.1,inner.1]

def texChildHeaderOldTable {q a b : Nat} (T : Table q a b) (hb : 0<b) :
    Table q a (TexChildHeaderAlphabet b) :=
  packedBFieldLiftTable (packedBFieldLiftTable T hb) (texHeaderBasePositive b hb)

theorem texChildHeaderOldRunProjection {q a b : Nat} (T : Table q a b) (hb : 0<b)
    (c : Configuration q a (TexChildHeaderAlphabet b)) (t : Nat) :
    packedBFieldProject hb (packedBFieldProject (texHeaderBasePositive b hb)
      (run (texChildHeaderOldTable T hb) c t))=
    run T (packedBFieldProject hb (packedBFieldProject (texHeaderBasePositive b hb) c)) t := by
  unfold texChildHeaderOldTable
  rw [packedBFieldLiftRun,packedBFieldLiftRun]

/-- Tiny classifier on the *retained short A ruler*; the second cell is
only required when the first test rejects the singleton. -/
theorem texShortAHeaderClassifier {a : Nat}
    (w : Int → Fin a) (Ap : Int) (high : Fin a → Bool) (e : Nat)
    (chart : ∀ i<2^e, high (w (Ap+Int.ofNat i))=decide (i+1=2^e)) :
    high (w Ap)=decide (e=0) ∧
    (0<e → 1<2^e ∧ high (w (Ap+1))=decide (e=1)) := by
  have atZero := chart 0 (Nat.two_pow_pos _)
  change high (w (Ap+0))=decide (1=2^e) at atZero
  rw [Int.add_zero] at atZero
  have mono (i j : Nat) (h : i≤j) : 2^i≤2^j :=
    Nat.pow_le_pow_right (by decide : 0<2) h
  refine ⟨?_,?_⟩
  · rw [atZero]
    by_cases z : e=0
    · subst e
      rfl
    · have two : 2≤2^e := mono 1 e (by omega)
      rw [decide_eq_false (show 1≠2^e by omega),decide_eq_false z]
  · intro p
    have two : 2≤2^e := mono 1 e (by omega)
    have i : 1<2^e := by omega
    refine ⟨i,?_⟩
    have observed := chart 1 i
    change high (w (Ap+1))=decide (2=2^e) at observed
    rw [observed]
    by_cases singleton : e=1
    · subst e
      rfl
    · have four : 4≤2^e := mono 2 e (by omega)
      rw [decide_eq_false (show 2≠2^e by omega),decide_eq_false singleton]

end TwoTapes.Physical.Preparation
