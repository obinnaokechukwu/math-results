module
public import WindowTexActualRecursiveI4EndpointReceiptMaterial
public import WindowUnaryConsumedScheduleClock
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Changing only the read/write lease witnesses cannot change a recursive
physical input. Original exact unary header and every logical column are used
unchanged. No converse to an ownership grant is assumed. -/
theorem texActualRecursiveFrameInputWidenOwnerMaterial
    {q a b k g pa pb:Nat}
    (zero entry:Fin q)(high:Fin a→Bool)(token first last:Fin b→Bool)
    (U:UnaryCountCodec a b pa pb)(V:TexStationaryRecordView pb k g)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))(epochStart row s K S:Nat)
    (A1 Bp:Int)(c:Configuration q a b)(logical:TexActualVirtualRecordMaterial k g)(ordinal cursor:Nat)
    (oldA oldB oldWA oldWB newA newB newWA newWB:Int→Prop)
    (aMono:∀z,oldA z→newA z) (bMono:∀z,oldB z→newB z)
    (waMono:∀z,oldWA z→newWA z) (wbMono:∀z,oldWB z→newWB z)
    (input:TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row s K S
      A1 Bp c logical ordinal cursor oldA oldB oldWA oldWB) :
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row s K S
      A1 Bp c logical ordinal cursor newA newB newWA newWB :=by
  obtain ⟨state,i1,header,unit,date,cursorBound,commands,aRect,bRect⟩:=input
  refine ⟨state,⟨i1.poseA,i1.poseB,i1.header,?_,i1.columns⟩,header,unit,date,cursorBound,commands,?_,?_⟩
  · exact fun i hi=>bMono _ (i1.own i hi)
  · intro z lo hi
    exact ⟨aMono z (aRect z lo hi).1,waMono z (aRect z lo hi).2⟩
  · intro z lo hi
    exact ⟨bMono z (bRect z lo hi).1,wbMono z (bRect z lo hi).2⟩

/-- The exact physical parent half-open rectangle is a valid ownership witness
on the same I1 entrance. Its original stationary record is inside this rectangle
because its physical header plus 4L+1 cells fits a lease of at least six L.
No assumed owner-to-rectangle converse and no new program are introduced. -/
theorem texActualRecursiveFrameInputExactRectangleOwnerMaterial
    {q a b k g pa pb:Nat}
    (zero entry:Fin q)(high:Fin a→Bool)(token first last:Fin b→Bool)
    (U:UnaryCountCodec a b pa pb)(V:TexStationaryRecordView pb k g)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))(epochStart row s K S:Nat)
    (A1 Bp:Int)(c:Configuration q a b)(logical:TexActualVirtualRecordMaterial k g)(ordinal cursor:Nat)
    (ownsA ownsB writesA writesB:Int→Prop)
    (size:6≤S)
    (input:TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row s K S
      A1 Bp c logical ordinal cursor ownsA ownsB writesA writesB) :
    let exactA:=fun z:Int=>A1≤z∧z<A1+Int.ofNat (K*2^s)
    let exactB:=fun z:Int=>Bp≤z∧z<Bp+Int.ofNat (S*2^s)
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row s K S
      A1 Bp c logical ordinal cursor exactA exactB writesA writesB :=by
  intro exactA exactB
  obtain ⟨state,i1,header,unit,date,cursorBound,commands,aRect,bRect⟩:=input
  refine ⟨state,⟨i1.poseA,i1.poseB,i1.header,?_,i1.columns⟩,header,unit,date,cursorBound,commands,?_,?_⟩
  · intro i hi
    have Lpos:0<2^s:=Nat.two_pow_pos _
    have sCap:s≤2^s:=unaryCountSizeBound s
    have cap:6*2^s≤S*2^s:=Nat.mul_le_mul_right _ size
    have index:s+i<S*2^s:=by omega
    have lower:0≤Int.ofNat (s+i):=Int.natCast_nonneg _
    have upper:Int.ofNat (s+i)<Int.ofNat (S*2^s):=Int.ofNat_lt.mpr index
    change Bp≤Bp+Int.ofNat s+Int.ofNat i ∧ Bp+Int.ofNat s+Int.ofNat i<Bp+Int.ofNat (S*2^s)
    have packed:Int.ofNat (s+i)=Int.ofNat s+Int.ofNat i:=Int.natCast_add s i
    rw [packed] at lower upper
    exact ⟨by omega,by omega⟩
  · intro z lo hi
    exact ⟨⟨lo,hi⟩,(aRect z lo hi).2⟩
  · intro z lo hi
    exact ⟨⟨lo,hi⟩,(bRect z lo hi).2⟩

/-- A proved actual child I4 endpoint can be re-owned by any other predicates
granting that very child's rectangle. The exact measured Work, returned
configuration, logical exit, proper prefixes, stationary fields and relative
tree are retained. The actual I4 head rectangle, not an assumption about
owner predicates, supplies the needed new ownership. -/
theorem texActualRecursiveEndpointReceiptReownFromRectangleMaterial
    {q u v a b k g:Nat}{OA OB:Type}
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))(coins:CoinTable)
    (returned:Fin q)(read:Fin b→Fin k→Fin g)(marked:Fin b→Fin k→Bool)
    (token first last:Fin b→Bool)
    (permanentA:Option (TexTwoTapeOriginalWord a b)→OA)
    (stationaryB:Option (TexTwoTapeOriginalWord a b)→OB)(recordLeft:Fin b→Bool)
    (epochStart price row s K S:Nat)(A1 Bp:Int)
    (c:Configuration q a b)(logical:TexActualVirtualRecordMaterial k g)
    (ctrl:Fin v)(ordinal coin cursor:Nat)(latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (oldA oldB newA newB:Int→Prop)
    (aGrant:∀z,A1≤z→z<A1+Int.ofNat (K*2^s)→newA z)
    (bGrant:∀z,Bp≤z→z<Bp+Int.ofNat (S*2^s)→newB z)
    (actual:TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last permanentA stationaryB recordLeft
      epochStart price row s K S A1 Bp c logical ctrl ordinal coin cursor latch oldA oldB):
    TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last permanentA stationaryB recordLeft
      epochStart price row s K S A1 Bp c logical ctrl ordinal coin cursor latch newA newB :=by
  obtain ⟨paid,finish,virt,ord,co,cur,lat,rows,out,tree,pos,mode,headA,headB,work,exit,curAt,ordAt,visits,firstness,header,Akeep,
    stat,posLeft,unitLeft,unit,beginAt,stopAt,cert⟩:=actual
  refine ⟨paid,finish,virt,ord,co,cur,lat,rows,out,tree,pos,mode,headA,headB,work,exit,curAt,ordAt,?_,firstness,header,Akeep,
    stat,posLeft,unitLeft,unit,beginAt,stopAt,cert⟩
  intro t ht z rs run
  have h:=visits t ht z rs run
  exact ⟨⟨aGrant _ h.2.1 h.2.2.1,bGrant _ h.2.2.2.1 h.2.2.2.2⟩,h.2⟩

end TwoTapes.Physical.Preparation
