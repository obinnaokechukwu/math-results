module
public import WindowTexSelectedStartupDeepCountFields
public import WindowUnaryActualRulerDoubleProtectedRows
public import WindowTexFixedActualSecondRulerStaticObserversMaterial
public import WindowTexFixedActualOriginalSecondDispatcherMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact selected second count deepest observers through the current
raw second-lane readbacks and true AB/BA writes. The stationary
recordEnd is retained separately by the actual B replace operation. -/
theorem texSelectedStartupSecondCountDeepRows {r a p b : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) :
    let U:=texFixedActualSecondCountCodec hw hc ha hb hA hr hp hB hbody hret
    let M:=texFixedActualSecondRulerMachine hw hc ha hb hA hr hp hB hbody hret
    let A:=texSelectedStartupDeepA ha0 hN hw ha hA hr
    let B:=texSelectedStartupDeepB h0 hc hb hp hB hbody hret
    let E:=fun w : Fin (TexFixedArithFullB p b)=>stationaryTaggedSlotLast (texHeaderBody hbody (unitRulerOld hret w))
    (∀ y,B (U.singleB y)=B y ∧ E (U.singleB y)=E y) ∧
    (∀ q x y,A (M q x y).writeA=A x ∧ B (M q x y).writeB=B y) ∧
    (∀ q x y,A (M q x y).writeA=A x ∧ E (M q x y).writeB=E y) := by
  intro U M A B E
  let aa:=UnitRulerB (ConsumedPackedB a)
  let bb:=TexFixedArithBase b
  let P:=texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
  let raw:=packedUnaryCount aa bb hw hc (fun _=>false) (fun _=>false) (fun _=>false)
  let ab:=rulerDoubleTable (consumedPackedAB aa bb hw hc)
  let ba:=rulerSwapTable (rulerDoubleTable (consumedPackedBA aa bb hw hc))
  let factorA:=fun v : Fin (ConsumedPackedA aa)=>consumedPackedKeepB ha0 (unitRulerOld hN (unitRulerOld hw v))
  let factorB:=fun v : Fin (ConsumedPackedB bb)=>stationarySlotOld (by decide : 0<2)
    (consumedPackedKeepB h0 (consumedPackedKeepB hc v))
  have replaceA (w v) : A (P.putA w v)=factorA v :=
    congrArg factorA (texFixedSecondAReplaceRead ha hA hr w v)
  have replaceB (w v) : B (P.putB w v)=factorB v :=
    congrArg factorB (texFixedSecondBReplaceRead hb hp hB hbody hret w v)
  have replaceE (w v) : E (P.putB w v)=E w := by
    change E (texFixedSecondBReplace hb hp hB hbody hret w v)=E w
    unfold texFixedSecondBReplace
    exact (texPreparedChildReplaceRawBBankFields hB hp hbody hret w _).2.2.1
  have aseed (w) : A (U.singleA w)=A w := by
    have eq:=replaceA w (raw.singleA (P.readA w))
    exact eq.trans (congrArg (fun z=>consumedPackedKeepB ha0 (unitRulerOld hN z)) (raw.seedKeepA _))
  have bseed (w) : B (U.singleB w)=B w := by
    have eq:=replaceB w (raw.singleB (P.readB w))
    exact eq.trans (congrArg (fun z=>stationarySlotOld (by decide : 0<2) (consumedPackedKeepB h0 z)) (raw.seedKeepB _))
  have bmark (w v) : B (U.putCount w v)=B w := by
    have eq:=replaceB w (raw.putCount (P.readB w) v)
    exact eq.trans (congrArg (fun z=>stationarySlotOld (by decide : 0<2) (consumedPackedKeepB h0 z)) (raw.countKeep _ _))
  have eseed (w) : E (U.singleB w)=E w := replaceE w (raw.singleB (P.readB w))
  have emark (w v) : E (U.putCount w v)=E w := replaceE w (raw.putCount (P.readB w) v)
  have bankRows (onA : Bool) (q : Fin 6) (x : Fin (TexSelectedAllocatorFullA r a)) (y : Fin (TexFixedArithFullB p b)) :
      let bank:=if onA then ab else ba
      let row:=texFixedSecondLiftBank P bank q x y
      A row.writeA=A x ∧ B row.writeB=B y ∧ E row.writeB=E y := by
    intro bank row
    let rr:=bank q (P.readA x) (P.readB y)
    have rawA : raw.keepA rr.writeA=raw.keepA (P.readA x) := by
      cases onA
      · exact (rulerDoubleTableProtectedRows (consumedPackedBA aa bb hw hc) q (P.readB y) (P.readA x)).2
      · exact congrArg raw.keepA (rulerDoubleTableProtectedRows (consumedPackedAB aa bb hw hc) q (P.readA x) (P.readB y)).1
    have rawB : raw.keepB rr.writeB=raw.keepB (P.readB y) := by
      cases onA
      · exact congrArg raw.keepB (rulerDoubleTableProtectedRows (consumedPackedBA aa bb hw hc) q (P.readB y) (P.readA x)).1
      · exact (consumedPackedABFactors hw hc _ _ (rulerDoubleTableProtectedRows (consumedPackedAB aa bb hw hc)
          q (P.readA x) (P.readB y)).2).1
    constructor
    · change A (if rr.writeA=P.readA x then x else P.putA x rr.writeA)=A x
      split
      · rfl
      · exact (replaceA _ _).trans (congrArg (fun z=>consumedPackedKeepB ha0 (unitRulerOld hN z)) rawA)
    · change B (if rr.writeB=P.readB y then y else P.putB y rr.writeB)=B y ∧
        E (if rr.writeB=P.readB y then y else P.putB y rr.writeB)=E y
      split
      · exact ⟨rfl,rfl⟩
      · exact ⟨(replaceB _ _).trans (congrArg (fun z=>stationarySlotOld (by decide : 0<2)
          (consumedPackedKeepB h0 z)) rawB),replaceE _ _⟩
  refine ⟨fun y=>⟨bseed y,eseed y⟩,?_,?_⟩
  · exact texActualUnaryCountAdditionalObserverRowsMaterial U _ _ A B aseed bseed bmark
      (fun q x y=>⟨(bankRows true q x y).1,(bankRows true q x y).2.1⟩)
      (fun q x y=>⟨(bankRows false q x y).1,(bankRows false q x y).2.1⟩)
  · exact texActualUnaryCountAdditionalObserverRowsMaterial U _ _ A E aseed eseed emark
      (fun q x y=>⟨(bankRows true q x y).1,(bankRows true q x y).2.2⟩)
      (fun q x y=>⟨(bankRows false q x y).1,(bankRows false q x y).2.2⟩)

/-- Current corrected dispatcher uses genuine stationary zero seed and
the selected second count; both preserve the same already-established
permanent fields. -/
theorem texActualSecondDispatcherObserverRows {a b X Y : Nat}
    (old : Table 116 a b) (second : Table 21 a b) (stamp : Fin b→Fin b)
    (A : Fin a→Fin X) (B : Fin b→Fin Y)
    (oldRows : ∀ q x y,A (old q x y).writeA=A x ∧ B (old q x y).writeB=B y)
    (newRows : ∀ q x y,A (second q x y).writeA=A x ∧ B (second q x y).writeB=B y)
    (stampRow : ∀ y,B (stamp y)=B y) :
    ∀ q x y,A (texOriginalSecondDispatcherWordRefinement stamp old second q x y).writeA=A x ∧
      B (texOriginalSecondDispatcherWordRefinement stamp old second q x y).writeB=B y := by
  intro q x y
  unfold texOriginalSecondDispatcherWordRefinement
  split
  · exact ⟨rfl,rfl⟩
  · split
    · exact ⟨rfl,stampRow y⟩
    · split
      · exact oldRows _ _ _
      · split
        · exact ⟨rfl,rfl⟩
        · exact newRows _ _ _

end TwoTapes.Physical.Preparation
