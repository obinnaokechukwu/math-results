module
public import WindowTexFixedActualSecondRulerMachine
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- This is the literal unary counting machine. The two supplied
observers are preserved by its actual singleton/count writes and by
each row in both actual doubling banks. No scratch equality is used. -/
theorem texActualUnaryCountAdditionalObserverRowsMaterial
    {a b pa pb X Y : Nat} (U : UnaryCountCodec a b pa pb)
    (ab ba : Table 6 a b) (A : Fin a→Fin X) (B : Fin b→Fin Y)
    (seedA : ∀ x,A (U.singleA x)=A x)
    (seedB : ∀ y,B (U.singleB y)=B y)
    (markB : ∀ y v,B (U.putCount y v)=B y)
    (abHeld : ∀ q x y, A (ab q x y).writeA=A x ∧ B (ab q x y).writeB=B y)
    (baHeld : ∀ q x y, A (ba q x y).writeA=A x ∧ B (ba q x y).writeB=B y) :
    ∀ q x y, A (unaryCountTable U ab ba q x y).writeA=A x ∧
      B (unaryCountTable U ab ba q x y).writeB=B y := by
  intro q x y
  by_cases hq : q.val<9
  · by_cases htoken : U.token (U.keepB y)=true
    · have choices : q.val=0 ∨ q.val=1 ∨ q.val=2 ∨ q.val=3 ∨ q.val=4 ∨
          q.val=5 ∨ q.val=6 ∨ q.val=7 ∨ q.val=8 := by omega
      rcases choices with h|h|h|h|h|h|h|h|h
      all_goals simp [unaryCountTable,htoken,h]
      all_goals repeat' split
      all_goals first
        | exact ⟨rfl,rfl⟩
        | exact ⟨seedA x,rfl⟩
        | exact ⟨rfl,seedB y⟩
        | exact ⟨rfl,markB y false⟩
        | exact ⟨rfl,markB y true⟩
    · simp [unaryCountTable,hq,htoken]
  · by_cases hl : q.val<11
    · simp [unaryCountTable,hq,hl]
    · by_cases h : q.val<16
      · simpa [unaryCountTable,hq,hl,h] using abHeld (Fin.ofNat 6 (q.val-11)) x y
      · simpa [unaryCountTable,hq,hl,h] using baHeld (Fin.ofNat 6 (q.val-16)) x y

/-- Preservation at every paid prefix, by actual write addresses. -/
theorem texActualObserverRowsEveryPrefixMaterial
    {n a b X Y : Nat} (T : Table n a b)
    (A : Fin a→Fin X) (B : Fin b→Fin Y)
    (held : ∀ q x y,A (T q x y).writeA=A x ∧ B (T q x y).writeB=B y)
    (c : Configuration n a b) (t : Nat) :
    (∀ z,A ((run T c t).tapeA z)=A (c.tapeA z)) ∧
    (∀ z,B ((run T c t).tapeB z)=B (c.tapeB z)) := by
  induction t with
  | zero => exact ⟨fun _=>rfl,fun _=>rfl⟩
  | succ t ih =>
    let p := run T c t
    let a := T p.state (p.tapeA p.headA) (p.tapeB p.headB)
    have row := held p.state (p.tapeA p.headA) (p.tapeB p.headB)
    constructor
    · intro z
      change A (overwrite p.tapeA p.headA a.writeA z)=A (c.tapeA z)
      by_cases hit : z=p.headA
      · subst z
        rw [overwrite,ite_eq_left rfl]
        exact row.1.trans (ih.1 _)
      · rw [overwrite,ite_eq_right hit]
        exact ih.1 _
    · intro z
      change B (overwrite p.tapeB p.headB a.writeB z)=B (c.tapeB z)
      by_cases hit : z=p.headB
      · subst z
        rw [overwrite,ite_eq_left rfl]
        exact row.2.trans (ih.2 _)
      · rw [overwrite,ite_eq_right hit]
        exact ih.2 _

/-- In the selected actual second ruler machine, the original long
A ruler and original physical B header flags are fixed under every
row, including first count paint and both real doubling banks. -/
theorem texFixedActualSecondRulerStaticObserversMaterial {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))) :

    let U := texFixedActualSecondCountCodec ha0 hb0 ha hb hA hr hp hB hbody hret
    let A := fun w => unitRulerBits (texPreparedChildRawA hA hr w)
    let B := fun w => texHeaderFlags hbody (unitRulerOld hret w)
    let M := texFixedActualSecondRulerMachine ha0 hb0 ha hb hA hr hp hB hbody hret
    (∀ v,B (U.singleB v)=B v) ∧
    (∀ q x y,A (M q x y).writeA=A x ∧ B (M q x y).writeB=B y) := by
  intro U A B M
  let P := texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
  have aput (w v) : A (P.putA w v)=A w := by
    change unitRulerBits (texPreparedChildRawA hA hr
      (texFixedSecondAReplace ha hA hr w v))=unitRulerBits (texPreparedChildRawA hA hr w)
    unfold texFixedSecondAReplace
    rw [(texPreparedChildReplaceRawAFields hA hr w _).1]
    exact (unitRulerPackFields ha v _).2
  have bput (w v) : B (P.putB w v)=B w := by
    change texHeaderFlags hbody (unitRulerOld hret
      (texFixedSecondBReplace hb hp hB hbody hret w v))=texHeaderFlags hbody (unitRulerOld hret w)
    unfold texFixedSecondBReplace
    exact (texPreparedChildReplaceRawBBankFields hB hp hbody hret w _).2.2.2.2.1
  let raw := packedUnaryCount a b ha0 hb0 (fun _ => false) (fun _ => false) (fun _ => false)
  have aseed (w) : A (U.singleA w)=A w := aput w (raw.singleA (P.readA w))
  have bseed (w) : B (U.singleB w)=B w := bput w (raw.singleB (P.readB w))
  have bmark (w v) : B (U.putCount w v)=B w := bput w (raw.putCount (P.readB w) v)
  have bankHeld (bank : Table 6 (ConsumedPackedA a) (ConsumedPackedB b))
      (q : Fin 6) (x : Fin (TexFixedSecondFullA r a)) (y : Fin (TexFixedSecondFullB p b)) :
      A (texFixedSecondLiftBank P bank q x y).writeA=A x ∧
      B (texFixedSecondLiftBank P bank q x y).writeB=B y := by
    let row := bank q (P.readA x) (P.readB y)
    constructor
    · change A (if row.writeA=P.readA x then x else P.putA x row.writeA)=A x
      split
      · rfl
      · exact aput _ _
    · change B (if row.writeB=P.readB y then y else P.putB y row.writeB)=B y
      split
      · rfl
      · exact bput _ _
  exact ⟨bseed,texActualUnaryCountAdditionalObserverRowsMaterial U _ _ A B
    aseed bseed bmark (bankHeld _) (bankHeld _)⟩

end TwoTapes.Physical.Preparation
