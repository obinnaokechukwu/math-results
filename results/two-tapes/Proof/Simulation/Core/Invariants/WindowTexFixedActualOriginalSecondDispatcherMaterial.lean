module
public import WindowTexOriginalSecondDispatcherWordRefinement
public import WindowTexFixedActualSecondRulerMachine

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- New explicitly named actual concrete original dispatcher. The
already chosen physical carrier and distinct second counter are
unchanged; the original zero row writes precisely its actual U.singleB.
No historical missing dispatcher definition is imported or identified. -/
def texFixedActualOriginalSecondDispatcher {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (base : Table 116 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b)) :
    Table 138 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b) :=
  let U := texFixedActualSecondCountCodec ha0 hb0 ha hb hA hr hp hB hbody hret
  let M := texFixedActualSecondRulerMachine ha0 hb0 ha hb hA hr hp hB hbody hret
  texOriginalSecondDispatcherWordRefinement U.singleB base M

end TwoTapes.Physical.Preparation
