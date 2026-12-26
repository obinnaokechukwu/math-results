module
public import WindowTexActualUnit13EndpointFieldsMaterial
public import WindowTexConcreteActualRunRectangleRawMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual unit13 returned physical custody, including literal
caller word, every raw exterior word and permanent/stationary
observers on the same actual returned witness. The actual Work
rectangle and every live prefix are taken from the original
native unit13 receipt, not an independently elected child. -/
theorem texActualUnit13ReturnedPhysicalCustodyMaterial
    {q u v a b k g:Nat}{OA OB:Type}
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))(coins:CoinTable)
    (returned:Fin q)(read:Fin b→Fin k→Fin g)(marked:Fin b→Fin k→Bool)
    (token:Fin b→Bool) (permanentA:Option (TexTwoTapeOriginalWord a b)→OA)
    (stationaryB:Option (TexTwoTapeOriginalWord a b)→OB)(recordLeft:Fin b→Bool)
    (epochStart price row K S:Nat)(A1 Bp:Int)
    (c:Configuration q a b)(logical:TexActualVirtualRecordMaterial k g)
    (ctrl:Fin v)(ordinal coin cursor:Nat)(latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB:Int→Prop)
    (finish:Configuration q a b)(virt:Fin v)(ord co cur:Nat)
    (lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (rows:List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (out:TexActualVirtualRecordMaterial k g)(tree:ClockTree)(actual : TexActualUnit13EndpointMaterial P source coins returned read marked token permanentA stationaryB recordLeft
      epochStart price row K S A1 Bp c logical ctrl ordinal coin cursor latch ownsA ownsB finish virt ord co cur lat rows out tree) :
    finish.state=returned ∧ finish.headA=A1 ∧ finish.headB=Bp ∧
    finish.tapeB (Bp-1)=c.tapeB (Bp-1) ∧ token (finish.tapeB Bp)=false ∧
    (∀ z,z<A1 ∨ A1+Int.ofNat K≤z → finish.tapeA z=c.tapeA z) ∧
    (∀ z,z<Bp ∨ Bp+Int.ofNat S≤z → finish.tapeB z=c.tapeB z) ∧
    (∀ z,permanentA (some (Sum.inl (finish.tapeA z)))=permanentA (some (Sum.inl (c.tapeA z)))) ∧
    (∀ i≤4,stationaryB (some (Sum.inr (finish.tapeB (Bp+Int.ofNat i))))=stationaryB (some (Sum.inr (c.tapeB (Bp+Int.ofNat i))))) ∧
    (∀ i≤4,recordLeft (finish.tapeB (Bp+Int.ofNat i))=recordLeft (c.tapeB (Bp+Int.ofNat i))) :=by
  let start:=texActualNonrootPhysicalWrap (u:=u) c ctrl ordinal coin cursor latch
  let stop:=texActualNonrootPhysicalWrap (u:=u) finish virt ord co cur lat
  have fields:=texActualUnit13EndpointFieldsMaterial P source coins returned read marked token permanentA stationaryB recordLeft
    epochStart price row K S A1 Bp c logical ctrl ordinal coin cursor latch ownsA ownsB finish virt ord co cur lat rows out tree actual
  have work:=fields.2.2.2.1
  have visits:=fields.2.2.2.2.2.2.2.1
  have Akeep:=fields.2.2.2.2.2.2.2.2.2.1
  have Bkeep:=fields.2.2.2.2.2.2.2.2.2.2.1
  have left:=fields.2.2.2.2.2.2.2.2.2.2.2.1
  have noToken:=fields.2.2.2.2.2.2.2.2.2.2.2.2.1
  have raw:=texConcreteActualRunRectangleRawMaterial (originalPaperPreDriver P) source coins A1 (A1+Int.ofNat K)
    Bp (Bp+Int.ofNat S) 13 start stop rows work (fun t ht z rs h=>(visits t ht.le z rs h).2)
  have Aext (z : Int) (off : z<A1 ∨ A1+Int.ofNat K≤z) : finish.tapeA z=c.tapeA z :=by
    have e:=raw.1 z off
    change some (Sum.inl (finish.tapeA z) : TexTwoTapeOriginalWord a b)=some (Sum.inl (c.tapeA z)) at e
    exact Sum.inl.inj (Option.some.inj e)
  have Bext (z : Int) (off : z<Bp ∨ Bp+Int.ofNat S≤z) : finish.tapeB z=c.tapeB z :=by
    have e:=raw.2 z off
    change some (Sum.inr (finish.tapeB z) : TexTwoTapeOriginalWord a b)=some (Sum.inr (c.tapeB z)) at e
    exact Sum.inr.inj (Option.some.inj e)
  exact ⟨fields.1,fields.2.1,fields.2.2.1,
    Bext (Bp-1) (Or.inl (sub_lt_self _ (by decide))),noToken,Aext,Bext,
    fun z=>Akeep 13 le_rfl stop rows work z, Bkeep,left⟩

end TwoTapes.Physical.Preparation
