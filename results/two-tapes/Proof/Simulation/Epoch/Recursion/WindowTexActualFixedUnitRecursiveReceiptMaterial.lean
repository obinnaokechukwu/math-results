module
public import WindowTexActualEpochFixedUnitBankMaterial
public import WindowTexActualRecursiveI4ExplicitDataMaterial
public import WindowTexActualReachedZeroVirtualExitMaterial
public import WindowTexActualReachedZeroPrefixFenceFirstnessMaterial
public import WindowTexActualReachedZeroPrefixBFieldCustodyMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The local unit branch of current recursive I4. Genuine entering
I1 grants the actual unit gate, five encoded columns and next
source command. The actual fixed unit bank, 13 paid local execution,
correct virtual exit, all-prefix custody and relative unit invoice
are proved together. The literal raw setter must supply the
read/mark lens and stationary/token laws. This does not assert an
outer fixed old table or positive recursion exists. -/
theorem texActualFixedUnitRecursiveReceiptMaterial
    {q a b k g pa pb : Nat}{OA OB : Type}
    (T : Table q a b) (zero entry returned : Fin q) (distinct : zero≠returned)
    (high : Fin a→Bool) (token first last : Fin b→Bool)
    (U : UnaryCountCodec a b pa pb) (V : TexStationaryRecordView pb k g)
    (blank : Fin g) (blankWord : Fin b)
    (putRecord : Fin b→(Fin k→Fin g)→(Fin k→Bool)→Fin b)
    (permanentA : Option (TexTwoTapeOriginalWord a b)→OA)
    (stationaryB : Option (TexTwoTapeOriginalWord a b)→OB)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (epochStart price row K S : Nat) (priceEnough : 13≤price) (aRoom : 1≤K) (bRoom : 5≤S)
    (A1 Bp : Int) (c : Configuration q a b) (logical : TexActualVirtualRecordMaterial k g)
    (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB : Int→Prop)
    (input : TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row 0 K S
      A1 Bp c logical ordinal cursor ownsA ownsB writesA writesB) :
    let read:=fun w j=>V.symbol (U.keepB w) j
    let marked:=fun w j=>V.marked (U.keepB w) j
    let unit:=texActualEpochFixedUnitBankMaterial (a:=a) blank read putRecord
    let launch:=texActualEpochFixedUnitLaunchMaterial blankWord
    let P:=texUnitSplitOriginalProgram T zero returned launch high unit
    (∀ w sy mk j,read (putRecord w sy mk) j=sy j ∧ marked (putRecord w sy mk) j=mk j) →
    (∀ w sy mk,token (putRecord w sy mk)=token w) →
    (∀ w sy mk,stationaryB (some (.inr (putRecord w sy mk)))=stationaryB (some (.inr w))) →
    TexActualRecursiveI4ReceiptMaterial P source coins returned read marked token first last permanentA stationaryB
      epochStart price row 0 K S A1 Bp c logical 0 ordinal coin cursor latch ownsA ownsB := by
  intro read marked unit launch P lens tokenKeeps stationaryKeeps
  obtain ⟨gate,i1,_header,unitGate,_date,credit,available,grantA,grantB⟩:=input
  obtain ⟨atA,atB,_decoded,_lease,columns⟩:=i1
  have zeroMode : c.state=zero := gate
  have zeroToken : token (c.tapeB Bp)=false := (unitGate rfl).1
  have highAt : high (c.tapeA c.headA)=true := by rw [atA]; exact (unitGate rfl).2
  obtain ⟨cmd,available0⟩:=available 0 (by decide)
  have fresh : source cursor=some cmd := by simpa only [Nat.add_zero] using available0
  let E:=texActualEpochUnitStateEquivMaterial b
  let initial : Fin 5→Fin b:=fun _=>blankWord
  let old:=texActualEpochFixedUnitOldFallbackMaterial (u:=10*b^5+1) (a:=a) (b:=b) (k:=k) (g:=g)
  let virtualNext:=texActualEpochFixedUnitVirtualNextMaterial (b:=b) (k:=k) (g:=g)
  let returnMode:=texActualEpochFixedUnitReturnModeMaterial E
  let dummy:=texActualEpochFixedUnitDummyMaterial (k:=k) blank
  let seed : Configuration (10*b^5+1) a b:=⟨launch,c.tapeA,c.tapeB,c.headA,c.headB⟩
  let command:=fun (_ : Fin k→Fin g) j=>((cmd j).1,texUnitMotionFromOriginal (cmd j).2)
  let R:=run (texUnitFiveRecordTable E read putRecord command) seed
  let words:=fun i : Fin 5=>c.tapeB (c.headB+Int.ofNat i.val)
  let finish : Configuration q a b:=⟨returned,(R 10).tapeA,(R 10).tapeB,(R 10).headA,(R 10).headB⟩
  let State:=TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q (10*b^5+1) 1 k g))
    (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))
  let start : State:=texActualNonrootPhysicalWrap (u:=10*b^5+1) c (0:Fin 1) ordinal coin cursor latch
  let stop : State:=texActualNonrootPhysicalWrap (u:=10*b^5+1) finish (0:Fin 1) (ordinal+1) 0 (cursor+1) (some ⟨cursor,cmd⟩)
  let headReport : TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g):=
    ⟨cursor,texTwoTapeOriginalHeads c,ordinal,none,none,none⟩
  let mid : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)):=
    [⟨cursor,texTwoTapeOriginalHeads (R 5),ordinal,none,none,some (texUnitEnteredReport read words)⟩,
     ⟨cursor,texTwoTapeOriginalHeads (R 5),ordinal+1,none,some ⟨cursor,cmd⟩,none⟩]
  let rows:=[headReport]++((texTwoTapeOriginalQuietReports R cursor ordinal 0 5++mid)++
      texTwoTapeOriginalQuietReports R (cursor+1) (ordinal+1) 5 5)
  have chart : TexActualVirtualStationaryColumns 1 read marked
      (fun i=>c.tapeB (c.headB+Int.ofNat i.val)) logical logical := by
    intro i j
    have raw:=columns i.val (by exact i.isLt) j
    have h : read (c.tapeB (c.headB+Int.ofNat i.val)) j=
        logical.data j (texActualFixedRecordCoordinate logical 1 i.val j) ∧
        marked (c.tapeB (c.headB+Int.ofNat i.val)) j=decide (i.val=2) := by
      change V.symbol (U.keepB (c.tapeB (c.headB+Int.ofNat i.val))) j=
        logical.data j (logical.head j+Int.ofNat i.val-Int.ofNat (2*1)) ∧
        V.marked (U.keepB (c.tapeB (c.headB+Int.ofNat i.val))) j=decide (i.val=2)
      simpa only [atB,unaryCountAddress,Nat.pow_zero,Nat.mul_one,show Int.ofNat 0=(0:Int) from rfl,Int.add_zero] using raw
    refine ⟨h.1,?_⟩
    have center:=texActualFixedRecordCoordinate_center logical 1 j
    have atCenter : texActualFixedRecordCoordinate logical 1 i.val j=logical.head j ↔ i.val=2 := by
      rw [←center]
      exact texActualFixedRecordCoordinate_eq_iff logical 1 i.val 2 j
    rw [h.2]
    by_cases centerIndex : i.val=2
    · rw [decide_eq_true centerIndex,decide_eq_true (atCenter.mpr centerIndex)]
    · rw [decide_eq_false centerIndex,decide_eq_false (fun h=>centerIndex (atCenter.mp h))]
  have actual:=texActualReachedZeroVirtualExitMaterial T zero returned high E read putRecord dummy old virtualNext returnMode
    c zeroMode highAt initial 0 cmd source coins ordinal coin cursor latch credit fresh logical marked lens chart
  have work : texUnitOriginalRunWork (originalPaperPreDriver P) source coins 13 start=some (stop,rows) := actual.1
  have virtual : TexActualVirtualExitMaterial source 1 cursor (Bp+Int.ofNat 0) read marked c finish logical
      (texActualVirtualRound logical cmd) rows := by
    rw [←atB,show (Int.ofNat 0 : Int)=0 from rfl,Int.add_zero]
    exact actual.2.1
  have aEnd : finish.headA=A1 := actual.2.2.1.trans atA
  have bEnd : finish.headB=Bp := actual.2.2.2.1.trans atB
  have fence:=texActualReachedZeroPrefixFenceFirstnessMaterial T zero returned high E read putRecord dummy old virtualNext returnMode
    c zeroMode highAt initial 0 cmd source coins ordinal coin cursor latch credit fresh distinct
  let observer:=fun w : Fin b=>(token w,stationaryB (some (.inr w)))
  have keeps (w : Fin b) (sy : Fin k→Fin g) (mk : Fin k→Bool) : observer (putRecord w sy mk)=observer w :=
    Prod.ext (tokenKeeps w sy mk) (stationaryKeeps w sy mk)
  have held:=texActualReachedZeroPrefixBFieldCustodyMaterial T zero returned high E read putRecord dummy old virtualNext returnMode
    c zeroMode highAt initial 0 cmd source coins ordinal coin cursor latch credit fresh observer keeps
  have aSize : (1:Int)≤Int.ofNat K := Int.ofNat_le.mpr aRoom
  have bSize : (5:Int)≤Int.ofNat S := Int.ofNat_le.mpr bRoom
  refine ⟨13,finish,0,ordinal+1,0,cursor+1,some ⟨cursor,cmd⟩,rows,texActualVirtualRound logical cmd,.leaf 0 13,
    by decide,rfl,aEnd,bEnd,work,virtual,rfl,rfl,?_,?_,?_,?_,?_,?_,rfl,rfl,?_⟩
  · intro t ht z rs reached
    have h:=(fence t ht z rs reached).1
    have a : z.work.header.heads 0=A1 := h.1.trans atA
    have bLo : Bp≤z.work.header.heads 1 := by rw [←atB]; exact h.2.1
    have bHi : z.work.header.heads 1≤Bp+4 := by rw [←atB]; exact h.2.2.1
    have aLo : A1≤z.work.header.heads 0 := by omega
    have aHi : z.work.header.heads 0<A1+Int.ofNat K := by omega
    have bUpper : z.work.header.heads 1<Bp+Int.ofNat S := by omega
    have ha : z.work.header.heads 0<A1+Int.ofNat (K*2^0) := by simpa only [Nat.pow_zero,Nat.mul_one] using aHi
    have hb : z.work.header.heads 1<Bp+Int.ofNat (S*2^0) := by simpa only [Nat.pow_zero,Nat.mul_one] using bUpper
    exact ⟨⟨(grantA _ aLo ha).1,(grantB _ bLo hb).1⟩,aLo,ha,bLo,hb⟩
  · intro t ht z rs reached
    rw [←atA,←atB]
    exact (fence t (by omega) z rs reached).2 ht
  · intro _ _ _ _ _ i hi
    omega
  · intro t ht z rs reached j
    have eq:=(fence t ht z rs reached).1.2.2.2 j
    change permanentA (z.work.tape (0,j))=permanentA (some (.inl (c.tapeA j)))
    rw [eq]
  · intro t ht z rs reached i _hi
    let addr:=Bp+Int.ofNat 0+Int.ofNat i
    obtain ⟨w,raw,obs⟩:=held t ht z rs reached addr
    change stationaryB (z.work.tape (1,addr))=stationaryB (some (.inr (c.tapeB addr)))
    rw [raw]
    exact congrArg Prod.snd obs
  · intro _
    obtain ⟨w,raw,obs⟩:=held 13 (by decide) stop rows work Bp
    change (some (.inr (finish.tapeB Bp)) : Option (TexTwoTapeOriginalWord a b))=some (.inr w) at raw
    have eq : finish.tapeB Bp=w := Sum.inr.inj (Option.some.inj raw)
    refine ⟨?_,rfl⟩
    rw [eq]
    exact (congrArg Prod.fst obs).trans zeroToken
  · exact ⟨ClockTree.TexExponentInvoice.unit 0 13 (by omega),ClockTree.TexFailureObservation.unit row 0 13⟩

end TwoTapes.Physical.Preparation
