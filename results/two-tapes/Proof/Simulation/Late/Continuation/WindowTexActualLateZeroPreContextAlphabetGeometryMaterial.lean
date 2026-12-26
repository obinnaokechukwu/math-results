module
public import WindowTexActualSelectedLateZeroMeasuredPreChildColumnsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

structure TexActualLateZeroMeasuredPreContextMaterialAlphabet (q Q uu vv p a b g gamma ar : Nat) where
  W : TexActualR6CoreWidthsMaterial
  ha0 : 0<a
  hp : 0<p
  hN : 0<ConsumedPackedB a
  hw : 0<UnitRulerB (ConsumedPackedB a)
  ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))
  hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
  h0 : 0<2*b
  hc : 0<TexFixedArithBase b
  hb : 0<ConsumedPackedB (TexFixedArithBase b)
  hB : 0<TexFixedArithRaw b
  hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b)))
  hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b))))
  hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))
  hg : 0<g
  kp : 0<W.lanes
  E : Fin p≃TexOriginalLogicalRecord W.lanes gamma

structure TexActualLateZeroMeasuredPreContextMaterialGeometry (q Q uu vv p a b g gamma ar : Nat) (alphabet:TexActualLateZeroMeasuredPreContextMaterialAlphabet q Q uu vv p a b g gamma ar) where
  before : Configuration Q (2*TexSelectedAllocatorFullA p a)
      (TexEpochRecordGuideSize g*TexFixedArithFullB p b)
  Aj : Int
  Bp : Int
  Bc : Int
  ALo : Int
  B0 : Int
  m : Nat
  s : Nat
  L : Nat
  K : Nat
  u : Nat
  mp : 0<m
  sp : 0<s
  up : 0<u
  room : 8≤K
  atA : before.headA=Aj
  atB : before.headB=ALo
  layout : Bc=Bp+Int.ofNat s+Int.ofNat (4*L+1+(alphabet.W.blocks+2)*m)
  arithEnd : ALo+Int.ofNat (u-1)=Bc-2

end TwoTapes.Physical.Preparation
