module
public import WindowUnaryBFieldPaintCore
public import WindowUnaryBReturnCore

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The original actually executed B stripe and B return rows
never inspect the proof-only kept projection. Two physical
painters with the same genuine source low test, destination stamp
and B return-low test install exactly the same original table,
even when their proof keepers have different finite codomains. -/
theorem texOriginalBStripeProofKeeperIndependence {a b p k : Nat}
    (old : Table 26 a b)
    (C : UnaryFramePaintCodec b a p) (D : UnaryFramePaintCodec b a k)
    (sameLowB : C.lowB=D.lowB) (sameStamp : C.stampA=D.stampA)
    (sameLowA : C.lowA=D.lowA) :
    unaryBReturnTable (unaryBFieldPaintTable old C) C.lowA=
      unaryBReturnTable (unaryBFieldPaintTable old D) D.lowA := by
  have paint : unaryFramePaintTable (unaryBFieldDormant (a:=b) (b:=a)) C=
      unaryFramePaintTable (unaryBFieldDormant (a:=b) (b:=a)) D := by
    funext q x y
    unfold unaryFramePaintTable
    rw [sameLowB,sameStamp]
  have stripe : unaryBFieldPaintTable old C=unaryBFieldPaintTable old D := by
    funext q x y
    unfold unaryBFieldPaintTable
    rw [paint]
  rw [stripe,sameLowA]

end TwoTapes.Physical.Preparation
