module
public import WindowTexActualEpochRootProductOrdinaryInputMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The literal selected A carrier positivity chart. No B alphabet
or dependent cold Fin field is needed to construct this proof. -/
structure TexActualFiniteSelectedRootAAlphabetMaterial (perm guides p : Nat) where
  ha0 : 0<TexActualEpochBaseAMaterial perm guides
  hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)
  hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
  ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
  hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
  fullA : 0<2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)

theorem texActualFiniteSelectedRootAAlphabetMaterial (perm guides p : Nat)
    (permPos : 0<perm) (guidePos : 0<guides) (pPos : 0<p):
    TexActualFiniteSelectedRootAAlphabetMaterial perm guides p :=by
  have rulerPos (n : Nat) (hn : 0<n) : 0<UnitRulerB n:=Nat.mul_pos hn (by decide)
  have packedPos (n : Nat) (hn : 0<n) : 0<ConsumedPackedB n:=rulerPos _ (rulerPos _ hn)
  have ha0 : 0<TexActualEpochBaseAMaterial perm guides:=Nat.mul_pos permPos guidePos
  have hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides):=packedPos _ ha0
  have hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)):=rulerPos _ hN
  have ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))):=rulerPos _ hw
  have hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))):=rulerPos _ ha
  have hAHead : 0<TexChildHeaderAlphabet (ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))):=
    packedPos _ hA
  have fullA : 0<2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides):=
    Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.mul_pos pPos hAHead)))
  exact ⟨ha0,hN,hw,ha,hA,fullA⟩

end TwoTapes.Physical.Preparation
