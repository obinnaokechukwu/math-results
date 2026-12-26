module
public import WindowTexActualFixedUnitRecursiveReceiptMaterial
public import WindowTexActualRecursiveI4EndpointReceiptMaterial
public import WindowTexActualOuterPreparedUnitReaderFieldsMaterial
public import WindowTexActualOuterASelectedCountCodecMaterial
public import WindowTexActualSharedUnitSelectedEndpointObserverMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual full selected raw unit endpoint. The one actual outer
A endpoint plane and genuine outer B guide plane are included.
The chosen original finite E is used identically by the actual
prepared U/V reader and actual raw unit writer. The true raw setter
lens, header token and original selected stationary+recordLeft
laws are proved, not extra hypotheses. Given an actually reached
I1 on the one supplied old table T, the single real installed unit
bank produces exact 13 paid current I4 endpoint. This is the local
unit base of the real recursive induction, not an assertion of a
complete outer T or positive branch realization. -/
theorem texActualSelectedFixedUnitEndpointMaterial
    {q a b r p pa pb h k g : Nat}{OA : Type}
    (hA : 0<ConsumedPackedA a) (hrA : 0<r) (b0 : 0<2*b)
    (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hB : 0<TexFixedArithRaw b) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))(hg : 0<h)
    (raw : UnaryCountCodec (ConsumedPackedA a) (TexFixedArithRaw b) pa pb)
    (E : Fin p≃(Fin k→Fin g×Bool)) (kPos : 0<k)
    (T : Table q (2*TexPreparedChildA r a) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (zero entry returned : Fin q) (distinct : zero≠returned)
    (high : Fin (2*TexPreparedChildA r a)→Bool)
    (blank : Fin g) (blankWord : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (permanentA : Option (TexTwoTapeOriginalWord (2*TexPreparedChildA r a)
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))→OA)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (epochStart price row K S : Nat) (priceEnough : 13≤price) (aRoom : 1≤K) (bRoom : 5≤S)
    (A1 Bp : Int) (c : Configuration q (2*TexPreparedChildA r a)
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (logical : TexActualVirtualRecordMaterial k g)
    (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB : Int→Prop) :
    let gr:=texEpochRecordGuidePos hg
    let base:=texPreparedBankCountCodec hA hrA hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(E d l).1,fun d l=>(E d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w j=>V.symbol (U.keepB w) j
    let marked:=fun w j=>V.marked (U.keepB w) j
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let put:=texActualSharedUnitPutMaterial hp hd hh hr gr E
    let stationary:=texActualSelectedStationaryEndpointObserveMaterial (a:=2*TexPreparedChildA r a) hp b0 hc hb hB hd hh hr hg
    let recordLeft:=texEpochRecordLeftRead hg
    let unit:=texActualEpochFixedUnitBankMaterial (a:=2*TexPreparedChildA r a) blank read put
    let launch:=texActualEpochFixedUnitLaunchMaterial blankWord
    let P:=texUnitSplitOriginalProgram T zero returned launch high unit
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row 0 K S
      A1 Bp c logical ordinal cursor ownsA ownsB writesA writesB →
    TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last permanentA stationary recordLeft
      epochStart price row 0 K S A1 Bp c logical 0 ordinal coin cursor latch ownsA ownsB := by
  intro gr base U V read marked token first last put stationary recordLeft unit launch P input
  let j0 : Fin k:=⟨0,kPos⟩
  have lens (w : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
      (sy : Fin k→Fin g) (mk : Fin k→Bool) (j : Fin k) : read (put w sy mk) j=sy j ∧ marked (put w sy mk) j=mk j := by
    have selected:=texActualOuterPreparedUnitReaderFieldsMaterial hA hrA hB hp hd hr hg raw E (put w sy mk) j
    have setter:=texActualSharedUnitPutLensAndObserverMaterial hp hd hh hr gr E w sy mk
    exact ⟨selected.1.trans (setter.1 j).1,selected.2.1.trans (setter.1 j).2⟩
  have tokenKeeps (w : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
      (sy : Fin k→Fin g) (mk : Fin k→Bool) : token (put w sy mk)=token w := by
    have afterRead:=texActualOuterPreparedUnitReaderFieldsMaterial hA hrA hB hp hd hr hg raw E (put w sy mk) j0
    have beforeRead:=texActualOuterPreparedUnitReaderFieldsMaterial hA hrA hB hp hd hr hg raw E w j0
    have setter:=texActualSharedUnitPutLensAndObserverMaterial hp hd hh hr gr E w sy mk
    exact afterRead.2.2.1.trans (setter.2.1.trans beforeRead.2.2.1.symm)
  let joint:=fun v : Option (TexTwoTapeOriginalWord (2*TexPreparedChildA r a)
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))=>
    (stationary v,match v with | some (.inr y)=>some (recordLeft y) | _=>none)
  have jointKeep (w : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
      (sy : Fin k→Fin g) (mk : Fin k→Bool) : joint (some (.inr (put w sy mk)))=joint (some (.inr w)) := by
    have selected:=texActualSharedUnitPutSelectedEndpointFieldsMaterial (a:=2*TexPreparedChildA r a)
      hp b0 hc hb hB hd hh hr hg E w sy mk
    exact Prod.ext selected.1 (congrArg some selected.2)
  have actual:=texActualFixedUnitRecursiveReceiptMaterial T zero entry returned distinct high token first last U V
    blank blankWord put permanentA joint source coins epochStart price row K S priceEnough aRoom bRoom
    A1 Bp c logical ordinal coin cursor latch ownsA ownsB writesA writesB input lens tokenKeeps jointKeep
  obtain ⟨paid,finish,virt,ord,co,cur,lat,rows,out,tree,paidPos,mode,headA,headB,work,exit,curAt,ordAt,visits,firstness,header,Akeep,
    Bkeep,unit,beginAt,stopAt,cert⟩:=actual
  refine ⟨paid,finish,virt,ord,co,cur,lat,rows,out,tree,paidPos,mode,headA,headB,work,exit,curAt,ordAt,visits,firstness,header,Akeep,
    ?_,?_,?_,unit,beginAt,stopAt,cert⟩
  · intro i hi
    have held:=Bkeep paid (Nat.le_refl _) _ _ work i hi
    exact congrArg Prod.fst held
  · intro impossible
    exact False.elim (Nat.lt_irrefl 0 impossible)
  · intro _ i hi
    have held:=Bkeep paid (Nat.le_refl _) _ _ work i hi
    have left:=congrArg Prod.snd held
    change (some (recordLeft (finish.tapeB (Bp+Int.ofNat 0+Int.ofNat i))) : Option Bool)=
      some (recordLeft (c.tapeB (Bp+Int.ofNat 0+Int.ofNat i))) at left
    exact Option.some.inj left

end TwoTapes.Physical.Preparation
