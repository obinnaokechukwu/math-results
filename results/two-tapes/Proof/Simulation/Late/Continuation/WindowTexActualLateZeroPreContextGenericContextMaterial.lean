module
public import WindowTexActualLateZeroPreContextGenericCoreProofsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

structure TexActualLateZeroPreContextGenericDataMaterial
    (A:Type) (G:A→Type)
    (C L R:(a:A)→G a→Type) (U:A→Type) where
  alphabet : A
  geometry : G alphabet
  chart : C alphabet geometry
  lease : L alphabet geometry
  control : R alphabet geometry
  unitData : U alphabet

structure TexActualLateZeroPreContextGenericFieldsMaterial
    (HeadA HeadB Opcode Token High BpGuide Copied Left EndMark:Prop) : Prop where
  headA : HeadA
  headB : HeadB
  opcode : Opcode
  token : Token
  high : High
  bpGuide : BpGuide
  copied : Copied
  left : Left
  endMark : EndMark

end TwoTapes.Physical.Preparation
