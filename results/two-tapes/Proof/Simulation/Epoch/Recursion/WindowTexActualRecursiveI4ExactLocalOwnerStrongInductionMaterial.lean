module
public import WindowTexActualStrictRecursiveIHWithExactParentOwnerMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Strong induction driver for the original fixed physical program.
The two explicit construction obligations are the actual unit and actual
positive local frame producers. The latter is invoked only on the same
current parent entrance and actual smaller recursive hypothesis, using the
exact local physical owner, not an assumed owner converse. The returned
actual child and parent receipt keep the same Work and relative tree. -/
theorem texActualRecursiveI4ExactLocalOwnerStrongInductionMaterial
    {q u v a b k g pa pb:Nat}{OA OB:Type}
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (zero entry returned:Fin q) (high:Fin a→Bool)
    (token first last:Fin b→Bool) (U:UnaryCountCodec a b pa pb) (V:TexStationaryRecordView pb k g)
    (read:Fin b→Fin k→Fin g) (marked:Fin b→Fin k→Bool)
    (permanentA:Option (TexTwoTapeOriginalWord a b)→OA)
    (stationaryB:Option (TexTwoTapeOriginalWord a b)→OB) (recordLeft:Fin b→Bool) (recordEnd:Fin b→Fin 2)
    (epochStart price K SB:Nat) (size:6≤SB)
    (ownsA ownsB writesA writesB:Int→Prop) :
    let contract:=fun s row A1 Bp c logical ctrl ordinal coin cursor latch (aOwner bOwner:Int→Prop)=>
      TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row s K SB
        A1 Bp c logical ordinal cursor aOwner bOwner writesA writesB →
      (∀i≤4*2^s,recordEnd (c.tapeB (Bp+Int.ofNat s+Int.ofNat i))=(if i=4*2^s then (1:Fin 2) else 0)) →
      (∀i≤4*2^s,recordLeft (c.tapeB (Bp+Int.ofNat s+Int.ofNat i))=decide (i=0)) →
      TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last permanentA stationaryB recordLeft
        epochStart price row s K SB A1 Bp c logical ctrl ordinal coin cursor latch aOwner bOwner
    (∀ row A1 Bp c logical ctrl ordinal coin cursor latch,
      contract 0 row A1 Bp c logical ctrl ordinal coin cursor latch ownsA ownsB) →
    (∀ s,0<s → ∀ row A1 Bp c logical ctrl ordinal coin cursor latch,
      let localA:=fun z:Int=>A1≤z∧z<A1+Int.ofNat (K*2^s)
      let localB:=fun z:Int=>Bp≤z∧z<Bp+Int.ofNat (SB*2^s)
      (∀ e,e<s → ∀ cr Ac Bchild cc lg virt o co cur lat,
        contract e cr Ac Bchild cc lg virt o co cur lat localA localB) →
      contract s row A1 Bp c logical ctrl ordinal coin cursor latch localA localB) →
    ∀ s row A1 Bp c logical ctrl ordinal coin cursor latch,
      contract s row A1 Bp c logical ctrl ordinal coin cursor latch ownsA ownsB :=by
  intro contract unit positive s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro row A1 Bp c logical ctrl ordinal coin cursor latch input endChart leftChart
    by_cases base:s=0
    · subst s
      exact unit row A1 Bp c logical ctrl ordinal coin cursor latch input endChart leftChart
    · have spos:0<s:=Nat.pos_of_ne_zero base
      let localA:=fun z:Int=>A1≤z∧z<A1+Int.ofNat (K*2^s)
      let localB:=fun z:Int=>Bp≤z∧z<Bp+Int.ofNat (SB*2^s)
      have localInput:=texActualRecursiveFrameInputExactRectangleOwnerMaterial zero entry high token first last U V source epochStart row s K SB
        A1 Bp c logical ordinal cursor ownsA ownsB writesA writesB size input
      have childGlobal (e row':Nat)(lt:e<s) (Ac Bchild:Int)(child:Configuration q a b)(lg:TexActualVirtualRecordMaterial k g)
          (virt:Fin v)(o co cur:Nat)(lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))) :
          contract e row' Ac Bchild child lg virt o co cur lat ownsA ownsB :=
        ih e lt row' Ac Bchild child lg virt o co cur lat
      have childLocal:=texActualStrictRecursiveIHWithExactParentOwnerMaterial P source coins zero entry returned high token first last U V read marked
        permanentA stationaryB recordLeft recordEnd epochStart price row s K SB A1 Bp c logical ordinal cursor ownsA ownsB writesA writesB input
        (fun e cr lt Ac Bchild child lg virt o co cur lat=>childGlobal e cr lt Ac Bchild child lg virt o co cur lat)
      have selected:=positive s spos row A1 Bp c logical ctrl ordinal coin cursor latch
        (fun e lt cr Ac Bchild cc lg virt o co cur lat=>childLocal e cr lt Ac Bchild cc lg virt o co cur lat)
        localInput endChart leftChart
      exact texActualRecursiveEndpointReceiptReownFromRectangleMaterial P source coins returned read marked token first last permanentA stationaryB recordLeft
        epochStart price row s K SB A1 Bp c logical ctrl ordinal coin cursor latch localA localB ownsA ownsB
        (fun z lo hi=>(input.2.2.2.2.2.2.2.1 z lo hi).1)
        (fun z lo hi=>(input.2.2.2.2.2.2.2.2 z lo hi).1) selected

end TwoTapes.Physical.Preparation
