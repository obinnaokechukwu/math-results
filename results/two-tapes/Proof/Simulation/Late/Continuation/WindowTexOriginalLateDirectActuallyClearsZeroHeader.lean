module
public import WindowTexActualPositiveChildStartDecoderMaterial
public import WindowTexActualEpochRecordLeftGuideLens

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Physical nonpositive header author on the once-selected B word.
There are no unary tokens for e=0. Clear the actual token and endpoint
bits at the real Bc without changing any record body, return digit or
outer lane/record guide. This is a paid row before the five-column
unit deposit, not a premise that old scratch happens to be empty. -/
def texOriginalLateDirectZeroHeaderPut {b r : Nat}
    (hb : 0<b) (hr : 0<TexChildHeaderAlphabet b) (gr : 0<r)
    (w : Fin (r*UnitRulerB (TexChildHeaderAlphabet b))) :
      Fin (r*UnitRulerB (TexChildHeaderAlphabet b)) :=
  let old := stationarySlotOld gr w
  let h := unitRulerOld hr old
  let fresh := unitRulerPack (texHeaderBasePositive b hb)
    (unitRulerPack hb (texHeaderBody hb h) (rulerTwoBits false false)) (0:Fin 4)
  stationarySlotWord (stationarySlotPayload gr w) (unitRulerPack hr fresh (unitRulerBits old))

theorem texOriginalLateDirectZeroHeaderPutFields {b r : Nat}
    (hb : 0<b) (hr : 0<TexChildHeaderAlphabet b) (gr : 0<r)
    (w : Fin (r*UnitRulerB (TexChildHeaderAlphabet b))) :
    let y := texOriginalLateDirectZeroHeaderPut hb hr gr w
    let before := unitRulerOld hr (stationarySlotOld gr w)
    let after := unitRulerOld hr (stationarySlotOld gr y)
    let H := texChildHeaderPackedWriter hb
    H.token after=false ∧ H.first after=false ∧ H.last after=false ∧
    H.preserved after=H.preserved before ∧
    unitRulerBits (stationarySlotOld gr y)=unitRulerBits (stationarySlotOld gr w) ∧
    stationarySlotPayload gr y=stationarySlotPayload gr w := by
  intro y before after H
  let fresh := unitRulerPack (texHeaderBasePositive b hb)
    (unitRulerPack hb (texHeaderBody hb before) (rulerTwoBits false false)) (0:Fin 4)
  have outer : stationarySlotOld gr y=unitRulerPack hr fresh
      (unitRulerBits (stationarySlotOld gr w)) := stationarySlotOld_word gr _ _
  have rawFields := unitRulerPackFields hr fresh (unitRulerBits (stationarySlotOld gr w))
  have afterEq : after=fresh := by
    change unitRulerOld hr (stationarySlotOld gr y)=fresh
    rw [outer]
    exact rawFields.1
  have f := unitRulerPackFields (texHeaderBasePositive b hb)
    (unitRulerPack hb (texHeaderBody hb before) (rulerTwoBits false false)) (0:Fin 4)
  have g := unitRulerPackFields hb (texHeaderBody hb before) (rulerTwoBits false false)
  have bits := rulerTwoBitsRead false false
  refine ⟨?_,?_,?_,?_,?_,stationarySlotPayload_word gr _ _⟩
  · change decide (unitRulerBits after=(1:Fin 4))=false
    rw [afterEq,f.2]
    decide
  · change rulerLowBit (unitRulerBits (unitRulerOld (texHeaderBasePositive b hb) after))=false
    rw [afterEq,f.1,g.2]
    exact bits.1
  · change rulerHighBit (unitRulerBits (unitRulerOld (texHeaderBasePositive b hb) after))=false
    rw [afterEq,f.1,g.2]
    exact bits.2
  · change unitRulerOld hb (unitRulerOld (texHeaderBasePositive b hb) after)=texHeaderBody hb before
    rw [afterEq,f.1,g.1]
  · rw [outer]
    exact rawFields.2

def texOriginalLateDirectZeroHeaderTable {a b r : Nat}
    (hb : 0<b) (hr : 0<TexChildHeaderAlphabet b) (gr : 0<r) :
    Table 2 a (r*UnitRulerB (TexChildHeaderAlphabet b)) :=
  fun q x y=>if q=0 then
    ⟨1,x,texOriginalLateDirectZeroHeaderPut hb hr gr y,.stay,.stay⟩
    else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalLateDirectActuallyClearsZeroHeader {a b r : Nat}
    (hb : 0<b) (hr : 0<TexChildHeaderAlphabet b) (gr : 0<r)
    (c : Configuration 2 a (r*UnitRulerB (TexChildHeaderAlphabet b)))
    (entry : c.state=0) (ownsA ownsB grant : Int→Prop)
    (aLease : ownsA c.headA) (bLease : ownsB c.headB) (ink : grant c.headB) :
    let T := texOriginalLateDirectZeroHeaderTable (a:=a) hb hr gr
    let R := run T c
    let y := R 1
    y=⟨1,c.tapeA,overwrite c.tapeB c.headB (texOriginalLateDirectZeroHeaderPut hb hr gr (c.tapeB c.headB)),
      c.headA,c.headB⟩ ∧
    texPositiveChildStartInReservedB hb hr (stationarySlotOld gr (y.tapeB c.headB))=false ∧
    (∀ t≤1,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    ∀ z,y.tapeB z≠c.tapeB z→grant z := by
  intro T R y
  have echo : overwrite c.tapeA c.headA (c.tapeA c.headA)=c.tapeA := by
    funext z
    by_cases h : z=c.headA <;> simp [overwrite,h]
  have final : y=⟨1,c.tapeA,overwrite c.tapeB c.headB
      (texOriginalLateDirectZeroHeaderPut hb hr gr (c.tapeB c.headB)),c.headA,c.headB⟩ := by
    change step T c=_
    unfold step
    simp only [T,texOriginalLateDirectZeroHeaderTable,entry,ite_true]
    rw [echo]
    simp only [Motion.delta,Int.add_zero]
  refine ⟨final,?_,?_,?_⟩
  · rw [final]
    change texPositiveChildStartInReservedB hb hr (stationarySlotOld gr
      (overwrite c.tapeB c.headB _ c.headB))=false
    rw [overwrite,ite_eq_left rfl]
    have h := (texOriginalLateDirectZeroHeaderPutFields hb hr gr (c.tapeB c.headB)).1
    change ((texChildHeaderPackedWriter hb).token (unitRulerOld hr (stationarySlotOld gr
      (texOriginalLateDirectZeroHeaderPut hb hr gr (c.tapeB c.headB)))) &&
      (texChildHeaderPackedWriter hb).first (unitRulerOld hr (stationarySlotOld gr
      (texOriginalLateDirectZeroHeaderPut hb hr gr (c.tapeB c.headB)))))=false
    rw [h]
    rfl
  · intro t ht
    rcases Nat.lt_or_eq_of_le ht with h|rfl
    · have z : t=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
      subst t
      exact ⟨aLease,bLease⟩
    · change ownsA y.headA ∧ ownsB y.headB
      rw [final]
      exact ⟨aLease,bLease⟩
  · intro z changed
    rw [final] at changed
    by_cases h : z=c.headB
    · exact h.symm ▸ ink
    · exact False.elim (changed (by simp [overwrite,h]))

end TwoTapes.Physical.Preparation
