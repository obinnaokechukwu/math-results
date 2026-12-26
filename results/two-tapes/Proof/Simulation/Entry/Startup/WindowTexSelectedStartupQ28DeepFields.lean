module
public import WindowTexSelectedStartupFirstCountDeepRows
public import WindowTexOriginalFixedCarrierLocalQ28
public import WindowTexPreparedActualAFramePainter
public import WindowTexPreparedChildBInnerStripeAtQ28
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Native Q28 literal table extension: every echo row retains both
observers and every actual stamp uses its exact selected setter. -/
theorem texActualFramePaintObserverRows {a b p X Y : Nat}
    (old : Table 24 a b) (C : UnaryFramePaintCodec a b p)
    (A : Fin a→Fin X) (B : Fin b→Fin Y)
    (prior : ∀ q x y,A (old q x y).writeA=A x ∧ B (old q x y).writeB=B y)
    (stamp : ∀ x lo hi,A (C.stampA x lo hi)=A x) :
    ∀ q x y,A (unaryFramePaintTable old C q x y).writeA=A x ∧
      B (unaryFramePaintTable old C q x y).writeB=B y := by
  intro q x y
  unfold unaryFramePaintTable
  split
  · dsimp only
    split
    · exact ⟨stamp _ _ _,rfl⟩
    · exact ⟨stamp _ _ _,rfl⟩
  · split
    · exact prior _ _ _
    · exact ⟨rfl,rfl⟩

theorem texActualQ28ObserverRows {a b pa pb aRaw bRaw X Y : Nat}
    {U : UnaryCountCodec a b pa pb} (V : UnaryCountRulerView U)
    (C : UnaryFramePaintCodec a b aRaw) (D : UnaryFramePaintCodec b a bRaw)
    (ab ba : Table 6 a b) (A : Fin a→Fin X) (B : Fin b→Fin Y)
    (count : ∀ q x y,A (unaryCountTable U ab ba q x y).writeA=A x ∧
      B (unaryCountTable U ab ba q x y).writeB=B y)
    (stampA : ∀ x lo hi,A (C.stampA x lo hi)=A x)
    (stampB : ∀ y lo hi,B (D.stampA y lo hi)=B y) :
    ∀ q x y,A (texOriginalFixedCarrierQ28Bank V C D ab ba q x y).writeA=A x ∧
      B (texOriginalFixedCarrierQ28Bank V C D ab ba q x y).writeB=B y := by
  let high:=unaryPainterContTable (unaryCountTable U ab ba) V.highB false
  have highRows : ∀ q x y,A (high q x y).writeA=A x ∧ B (high q x y).writeB=B y := by
    intro q x y
    unfold high unaryPainterContTable
    split
    · split
      · exact ⟨rfl,rfl⟩
      · exact ⟨rfl,rfl⟩
    · split
      · exact count _ _ _
      · split
        · exact ⟨rfl,rfl⟩
        · split
          · exact ⟨rfl,rfl⟩
          · exact ⟨rfl,rfl⟩
  let paint:=unaryFramePaintTable high C
  have paintRows := texActualFramePaintObserverRows high C A B highRows stampA
  have donorRows := texActualFramePaintObserverRows (unaryBFieldDormant : Table 24 b a) D B A
    (fun _ _ _=>⟨rfl,rfl⟩) stampB
  let stripe:=unaryBFieldPaintTable paint D
  have stripeRows : ∀ q x y,A (stripe q x y).writeA=A x ∧ B (stripe q x y).writeB=B y := by
    intro q x y
    unfold stripe unaryBFieldPaintTable
    split
    · dsimp only
      have h:=donorRows (if q=25 then 21 else 24) y x
      exact ⟨h.2,h.1⟩
    · split
      · exact paintRows _ _ _
      · exact ⟨rfl,rfl⟩
  intro q x y
  change A (unaryBReturnTable stripe D.lowA q x y).writeA=A x ∧
    B (unaryBReturnTable stripe D.lowA q x y).writeB=B y
  unfold unaryBReturnTable
  split
  · split
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  · split
    · exact stripeRows _ _ _
    · exact ⟨rfl,rfl⟩

/-- Genuine selected raw Fin29 q0 through the first long/stripe/home
phase. The A long paint retains its native keepA. The B stripe changes
only its own inner ruler; the actual lower shelf projection and
stationary recordEnd are retained by the literal writer. -/
theorem texSelectedStartupQ28DeepEveryPrefix {r a p b : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (c : Configuration 29 (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b)) (t : Nat) :
    let aa:=ConsumedPackedA (UnitRulerB (ConsumedPackedB a))
    let bb:=UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    let Vraw:=texConsumedPackedOuterRulerView ha hinner (fun _=>false) (fun _=>false) (fun _=>false)
    let V:=texPreparedBankRulerView hA hr hB hp hbody hret Vraw
    let C:=texPreparedActualAFramePainter ha hinner hr hp hA hB hbody hret
    let D:=texPreparedChildBInnerStripePainter hs hinner hB hp hbody hret C.lowA
    let ab:=texPreparedLiftSixBank hA hr hB hp hbody hret (rulerDoubleTable (consumedPackedAB aa bb ha hinner))
    let ba:=texPreparedLiftSixBank hA hr hB hp hbody hret (rulerSwapTable (rulerDoubleTable (consumedPackedBA aa bb ha hinner)))
    let T:=texOriginalFixedCarrierQ28Bank V C D ab ba
    let A:=texSelectedStartupDeepA ha0 hN hw ha hA hr
    let B:=texSelectedStartupDeepB h0 hc hb hp hB hbody hret
    let E:=fun w : Fin (TexFixedArithFullB p b)=>stationaryTaggedSlotLast (texHeaderBody hbody (unitRulerOld hret w))
    (∀ q x y,A (T q x y).writeA=A x ∧ B (T q x y).writeB=B y) ∧
    (∀ q x y,A (T q x y).writeA=A x ∧ E (T q x y).writeB=E y) ∧
    (∀ z,A ((run T c t).tapeA z)=A (c.tapeA z)) ∧
    (∀ z,B ((run T c t).tapeB z)=B (c.tapeB z)) ∧
    (∀ z,E ((run T c t).tapeB z)=E (c.tapeB z)) := by
  intro aa bb Vraw V C D ab ba T A B E
  let raw:=packedUnaryCount aa bb ha hinner (fun _=>false) (fun _=>false) (fun _=>false)
  let U:=texPreparedBankCountCodec hA hr hB hp hbody hret raw
  obtain ⟨seedA,markB,seedB⟩:=texSelectedStartupFirstCountDeepFields ha0 hN hw ha hA hr h0 hc hb hinner hp hB hbody hret
  have pairRows:=texSelectedStartupFirstCountBankDeepRows ha0 hN hw ha hA hr h0 hc hb hinner hp hB hbody hret
  have aRows : ∀ q x y,A (unaryCountTable U ab ba q x y).writeA=A x ∧ B (unaryCountTable U ab ba q x y).writeB=B y :=
    texActualUnaryCountAdditionalObserverRowsMaterial U ab ba A B seedA
      (fun y=>(seedB y).1) (fun y v=>(markB y v).1)
      (fun q x y=>⟨(pairRows true q x y).1,(pairRows true q x y).2.1⟩)
      (fun q x y=>⟨(pairRows false q x y).1,(pairRows false q x y).2.1⟩)
  have eRows : ∀ q x y,A (unaryCountTable U ab ba q x y).writeA=A x ∧ E (unaryCountTable U ab ba q x y).writeB=E y :=
    texActualUnaryCountAdditionalObserverRowsMaterial U ab ba A E seedA
      (fun y=>(seedB y).2) (fun y v=>(markB y v).2)
      (fun q x y=>⟨(pairRows true q x y).1,(pairRows true q x y).2.2⟩)
      (fun q x y=>⟨(pairRows false q x y).1,(pairRows false q x y).2.2⟩)
  have stampA (x : Fin (TexSelectedAllocatorFullA r a)) (lo hi : Bool) : A (C.stampA x lo hi)=A x :=
    congrArg (fun v=>consumedPackedKeepB ha0 (unitRulerOld hN (unitRulerOld hw v))) (C.wroteKeep x lo hi)
  have stampB (y : Fin (TexFixedArithFullB p b)) (lo hi : Bool) : B (D.stampA y lo hi)=B y := by
    have h:=(texPreparedChildPutInnerStripeFields hs hinner hB hp hbody hret y (rulerTwoBits lo hi)).2.1
    exact congrArg (fun v=>stationarySlotOld (by decide : 0<2)
      (consumedPackedKeepB h0 (consumedPackedKeepB hc (unaryShortShelfOld hb v)))) h
  have stampE (y : Fin (TexFixedArithFullB p b)) (lo hi : Bool) : E (D.stampA y lo hi)=E y :=
    (texPreparedChildPutInnerStripeFields hs hinner hB hp hbody hret y (rulerTwoBits lo hi)).2.2.2.2.2.2.1
  have deepRows:=texActualQ28ObserverRows V C D ab ba A B aRows stampA stampB
  have endRows:=texActualQ28ObserverRows V C D ab ba A E eRows stampA stampE
  have deep:=texActualObserverRowsEveryPrefixMaterial T A B deepRows c t
  have ends:=texActualObserverRowsEveryPrefixMaterial T A E endRows c t
  exact ⟨deepRows,endRows,deep.1,deep.2,ends.2⟩

end TwoTapes.Physical.Preparation
