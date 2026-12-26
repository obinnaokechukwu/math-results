module
public import WindowTexActualEpochUnitOpenAuthorMountedMaterial
public import WindowTexActualEpochSentinelRootSelectorsMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualEpochUnitRootOpenMasterProductTwelveMaterial
public import WindowTexActualEpochUnitRootCloseMasterProductTwelveMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The same actual opening-and-author fixed S takes the genuine
launch selector row, reading the actual zero header still at the
root home. Fifteen previous ticks plus one real selector tick.
The first zero-mode endpoint has the real initial record and
caller cell; no source command has yet been serviced. -/
theorem texActualEpochUnitOpenLaunchMountedMaterial {q a b r opening closing : Nat}
    (hb : 0<b) (hr : 0<TexChildHeaderAlphabet b) (gr : 0<r)
    (core : Table q (2*a) (r*UnitRulerB (TexChildHeaderAlphabet b)))
    (rest : TexActualEpochGlobalPhaseTablesMaterial (2*a) (r*UnitRulerB (TexChildHeaderAlphabet b)) opening closing)
    (unitOpen : Table 12 (2*a) (r*UnitRulerB (TexChildHeaderAlphabet b)))
    (peek rootEntry zero producerOld liveOld doneOld : Fin q) (home low : Fin a → Bool)
    (peekProd : peek≠producerOld) (peekLive : peek≠liveOld)
    (c : Configuration 12 (2*a) (r*UnitRulerB (TexChildHeaderAlphabet b)))
    (ownsA ownsB writesB : Int → Prop)
    (openCut : TexEpochMeasuredBankCut unitOpen c 11 (11:Fin 12) ownsA ownsB)
    (left : ownsB ((run unitOpen c 11).headB-1)) (grant : writesB ((run unitOpen c 11).headB-1))
    (zeroAtHome : (texChildHeaderPackedWriter hb).token (unitRulerOld hr (stationarySlotOld gr
      ((run unitOpen c 11).tapeB (run unitOpen c 11).headB)))=false) :
    let T:=texActualEpochUnitOpenAuthorPhasesMaterial hb hr gr rest unitOpen
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let H:=texChildHeaderPackedWriter hb
    let token:=fun w=>H.token (unitRulerOld hr (stationarySlotOld gr w))
    let S:=texActualEpochSentinelTableMaterial core (texActualLaneGuideCallerCode gr) token T peek rootEntry zero
      (phaseSpliceOldMode E producerOld) (phaseSpliceOldMode E liveOld) (phaseSpliceOldMode E doneOld) home low
    let DO:=texActualEpochNamedBankMaterial q T 0
    let cfgOpen:=fun d : Configuration 12 (2*a) (r*UnitRulerB (TexChildHeaderAlphabet b))=>
      (⟨Fin.castSucc (texActualEpochStaticBankModeMaterial DO d.state),d.tapeA,d.tapeB,d.headA,d.headB⟩ :
        Configuration (q+E+1) (2*a) (r*UnitRulerB (TexChildHeaderAlphabet b)))
    let seed:=cfgOpen c
    let openOut:=run unitOpen c 11
    let R:=run S seed
    let z:=openOut.headB-1
    let out:=R 16
    out.state=texActualEpochSentinelOldModeMaterial opening closing zero ∧
    (∀ t<16,(R t).state≠texActualEpochSentinelOldModeMaterial opening closing zero) ∧
    (∀ t≤16,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    out.headA=openOut.headA ∧ out.headB=openOut.headB ∧ out.tapeA=openOut.tapeA ∧
    (∀ w,w≠z → out.tapeB w=openOut.tapeB w) ∧
    texActualLaneGuideCallerCode gr (out.tapeB z)=0 ∧ token (out.tapeB z)=false ∧
    H.first (unitRulerOld hr (stationarySlotOld gr (out.tapeB z)))=false ∧
    H.last (unitRulerOld hr (stationarySlotOld gr (out.tapeB z)))=false ∧
    token (out.tapeB out.headB)=false :=by
  intro T E H token S DO cfgOpen seed openOut R z out
  obtain ⟨_openRows,_openNext,_authorRows,final,away,visits,homeA,homeB,heldA,heldB,code,callerToken,first,last⟩:=
    texActualEpochUnitOpenAuthorMountedMaterial hb hr gr core rest unitOpen peek rootEntry zero producerOld liveOld doneOld home low
      c ownsA ownsB writesB openCut left grant
  have address : openOut.headB≠z :=by dsimp [z]; omega
  have homePose : (R 15).headB=openOut.headB :=homeB
  have rawHome : (R 15).tapeB openOut.headB=openOut.tapeB openOut.headB :=heldB _ address
  have tokenAt : token ((R 15).tapeB (R 15).headB)=false :=by
    rw [homePose,rawHome]
    exact zeroAtHome
  have launchState : (R 15).state=Fin.castSucc (texActualEpochGlobalLaunchModeMaterial q opening closing) :=
    congrArg Configuration.state final
  let before:=R 15
  have selector:= (texActualEpochSentinelRootSelectorsMaterial core (texActualLaneGuideCallerCode gr) token T
    peek rootEntry zero producerOld liveOld doneOld home low peekProd peekLive (before.tapeA before.headA) (before.tapeB before.headB)).2.1
  have row : S before.state (before.tapeA before.headA) (before.tapeB before.headB)=
      ⟨texActualEpochSentinelOldModeMaterial opening closing zero,before.tapeA before.headA,before.tapeB before.headB,.stay,.stay⟩ :=by
    have actualState : before.state=Fin.castSucc (texActualEpochGlobalLaunchModeMaterial q opening closing) :=launchState
    have actualToken : token (before.tapeB before.headB)=false :=tokenAt
    rw [actualState]
    rw [actualToken] at selector
    exact selector
  have echo {n : Nat} (w : Int → Fin n) (i : Int) : overwrite w i (w i)=w :=by
    funext j
    by_cases eq:j=i <;> simp [overwrite,eq]
  have actual : out=⟨texActualEpochSentinelOldModeMaterial opening closing zero,before.tapeA,before.tapeB,before.headA,before.headB⟩ :=by
    change step S before=_
    unfold step
    rw [row]
    change (⟨texActualEpochSentinelOldModeMaterial opening closing zero,overwrite before.tapeA before.headA (before.tapeA before.headA),
      overwrite before.tapeB before.headB (before.tapeB before.headB),before.headA+0,before.headB+0⟩ :
      Configuration (q+E+1) (2*a) (r*UnitRulerB (TexChildHeaderAlphabet b)))=_
    rw [echo,echo,Int.add_zero,Int.add_zero]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [actual]
  · intro t ht
    exact away t (Nat.le_of_lt_succ ht)
  · intro t ht
    by_cases early:t≤15
    · exact visits t early
    · have date : t=16 :=by omega
      rw [date]
      change ownsA out.headA∧ownsB out.headB
      rw [actual]
      exact visits 15 le_rfl
  · rw [actual]; exact homeA
  · rw [actual]; exact homeB
  · rw [actual]; exact heldA
  · intro w hw
    rw [actual]
    exact heldB w hw
  · rw [actual]; exact code
  · rw [actual]; exact callerToken
  · rw [actual]; exact first
  · rw [actual]; exact last
  · rw [actual]; exact tokenAt

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The genuine concrete common permanent×guide A and protected
master B root opens on the one selected physical table. The actual
unit opening and closing banks and root author are fixed before
execution; positive/general phase choices remain explicit. The
cold input is the ordinary-input finite encoding, no supplied
record or epoch trace. Sixteen paid physical ticks reach the
first actual zero frame. Its real initial record/master/caller
charts and both root homes are retained. -/
theorem texActualEpochSelectedUnitMasterOpeningLaunchMaterial {q perm guides base p h k g opening closing : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hbase : 0<base) (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base))) (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (D : (Fin (k+1) → Bool)≃Fin h) (EP : Fin perm≃(Fin k → Fin g×Bool)) (EG : Fin guides≃(Fin k → Bool))
    (E : Fin p≃(Fin k → Fin g×Bool))
    (coldA : Fin (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)))
    (coldB : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)))
    (blank : Fin g) (ordinary : Int → Fin g) (Bparent : Int)
    (ownsA ownsB writesA writesB : Int → Prop)
    (leaseA : ∀ z,(-2:Int)≤z → z≤2 → ownsA z)
    (leaseB : ∀ i≤4,ownsB (Bparent+Int.ofNat i)∧writesB (Bparent+Int.ofNat i))
    (writeMark : writesA 0) (callerOwn : ownsB (Bparent-1)) (callerWrite : writesB (Bparent-1)) :
    let gr:=texEpochRecordGuidePos hg
    let A:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)
    let B:=TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)
    ∀ (core : Table q A B) (other : TexActualEpochGlobalPhaseTablesMaterial A B opening closing)
      (peek rootEntry zero producerOld liveOld doneOld : Fin q)
      (home low : Fin (TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)) → Bool),
    peek≠producerOld → peek≠liveOld →
    let rest : TexActualEpochGlobalPhaseTablesMaterial A B opening closing :=
      {other with unitClose:=texActualEpochUnitRootCloseMasterProductTwelveTableMaterial ha0 hN hw ha hA hp hd hh hr hg EP E}
    let openingTable:=texActualEpochUnitRootOpenMasterProductTwelveTableMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg D EP E
    let T:=texActualEpochUnitOpenAuthorPhasesMaterial hd hr gr rest openingTable
    let extra:=texActualEpochGlobalExtraMaterial opening closing
    let H:=texChildHeaderPackedWriter hd
    let token:=fun w=>H.token (unitRulerOld hr (stationarySlotOld gr w))
    let S:=texActualEpochSentinelTableMaterial core (texActualLaneGuideCallerCode gr) token T peek rootEntry zero
      (phaseSpliceOldMode extra producerOld) (phaseSpliceOldMode extra liveOld) (phaseSpliceOldMode extra doneOld) home low
    let c : Configuration 12 A B:=
      ⟨0,(fun z=>texActualEpochRootProductOrdinaryInputWordMaterial ha0 hN hw ha hA hp EP EG coldA blank (ordinary z)),
        (fun _=>coldB),0,Bparent⟩
    let DO:=texActualEpochNamedBankMaterial q T 0
    let seed : Configuration (q+extra+1) A B:=
      ⟨Fin.castSucc (texActualEpochStaticBankModeMaterial DO c.state),c.tapeA,c.tapeB,c.headA,c.headB⟩
    let R:=run S seed
    let out:=R 16
    let openOut:=run openingTable c 11
    let logical : TexActualVirtualRecordMaterial k g:=⟨fun j z=>if j.val=0 then ordinary z else blank,fun _=>0⟩
    let readA:=texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP
    let guideA:=texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG
    let readB:=texActualSharedUnitLaneMaterial hp hd hh hr gr E
    let endRead:=texActualEpochRootRecordEndReadMaterial hd hh hr hg
    let master:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg
    let high:=fun w : Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    let zeroMode:=texActualEpochSentinelOldModeMaterial opening closing zero
    TexEpochMeasuredBankCut S seed 16 zeroMode ownsA ownsB ∧ out.headA=0 ∧ out.headB=Bparent ∧
    (∀ z j,readA (out.tapeA z) j=(logical.data j z,decide (z=0))) ∧
    (∀ z j,guideA (out.tapeA z) j=false) ∧
    (∀ i<5,∀ j,readB (out.tapeB (Bparent+Int.ofNat i)) j=(logical.data j ((-2:Int)+Int.ofNat i),decide (i=2))) ∧
    (∀ i<5,endRead (out.tapeB (Bparent+Int.ofNat i))=(if i=4 then (1:Fin 2) else 0)) ∧
    (∀ i<5,texEpochRecordLeftRead hg (out.tapeB (Bparent+Int.ofNat i))=decide (i=0)) ∧
    (∀ i<5,∀ j,texEpochLaneGuideRead D hg (out.tapeB (Bparent+Int.ofNat i)) j=false) ∧
    texActualSharedUnitTokenMaterial hr gr (out.tapeB Bparent)=false ∧ high (out.tapeA 0)=true ∧
    (rulerLowBit (unitRulerBits (master (out.tapeB Bparent)))=true ∧ rulerHighBit (unitRulerBits (master (out.tapeB Bparent)))=true) ∧
    texActualLaneGuideCallerCode gr (out.tapeB (Bparent-1))=0 ∧ token (out.tapeB (Bparent-1))=false ∧
    H.first (unitRulerOld hr (stationarySlotOld gr (out.tapeB (Bparent-1))))=false ∧
    H.last (unitRulerOld hr (stationarySlotOld gr (out.tapeB (Bparent-1))))=false ∧
    (∀ z,z≠0 → out.tapeA z=c.tapeA z) ∧
    (∀ z,z<Bparent-1 ∨ Bparent+4<z → out.tapeB z=c.tapeB z) ∧
    out.tapeA=openOut.tapeA :=by
  intro gr A B core other peek rootEntry zero producerOld liveOld doneOld home low peekProd peekLive rest openingTable T extra H token S c DO seed R out openOut logical readA guideA readB endRead master high zeroMode
  obtain ⟨openCut,openHomeA,openHomeB,perm,guide,cols,ends,lefts,laneGuides,zeroToken,rootHigh,masterBits,awayA,awayB,_heldA,_heldB⟩:=
    texActualEpochUnitRootOpenMasterProductTwelveMeasuredMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg
      D EP EG E coldA coldB blank ordinary Bparent ownsA ownsB writesA writesB leaseA leaseB writeMark
  have leftOwn : ownsB (openOut.headB-1) :=by rw [openHomeB]; exact callerOwn
  have leftWrite : writesB (openOut.headB-1) :=by rw [openHomeB]; exact callerWrite
  have tokenAt : H.token (unitRulerOld hr (stationarySlotOld gr (openOut.tapeB openOut.headB)))=false :=by
    rw [openHomeB]
    exact zeroToken
  obtain ⟨hit,first,visits,homeA,homeB,heldA,heldB,code,headerToken,headerFirst,headerLast,_homeToken⟩:=
    texActualEpochUnitOpenLaunchMountedMaterial hd hr gr core rest openingTable peek rootEntry zero producerOld liveOld doneOld home low
      peekProd peekLive c ownsA ownsB writesB openCut leftOwn leftWrite tokenAt
  have sameA : out.tapeA=openOut.tapeA :=heldA
  have sameB (z : Int) (off : z≠Bparent-1) : out.tapeB z=openOut.tapeB z :=by
    apply heldB z
    rw [openHomeB]
    exact off
  have columnSame (i : Nat) : out.tapeB (Bparent+Int.ofNat i)=openOut.tapeB (Bparent+Int.ofNat i) :=by
    apply sameB
    have nonneg : 0≤Int.ofNat i :=Int.natCast_nonneg _
    omega
  have homeSame : out.tapeB Bparent=openOut.tapeB Bparent :=sameB Bparent (by omega)
  have callerAddress : openOut.headB-1=Bparent-1 :=by rw [openHomeB]
  refine ⟨⟨first,hit,visits⟩,homeA.trans openHomeA,homeB.trans openHomeB,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,sameA⟩
  · intro z j
    rw [sameA]
    exact perm z j
  · intro z j
    rw [sameA]
    exact guide z j
  · intro i hi j
    rw [columnSame i]
    exact cols i hi j
  · intro i hi
    rw [columnSame i]
    exact ends i hi
  · intro i hi
    rw [columnSame i]
    exact lefts i hi
  · intro i hi j
    rw [columnSame i]
    exact laneGuides i hi j
  · rw [homeSame]
    exact zeroToken
  · rw [sameA]
    exact rootHigh
  · rw [homeSame]
    exact masterBits
  · rw [callerAddress] at code
    exact code
  · rw [callerAddress] at headerToken
    exact headerToken
  · rw [callerAddress] at headerFirst
    exact headerFirst
  · rw [callerAddress] at headerLast
    exact headerLast
  · intro z off
    rw [sameA]
    exact awayA z off
  · intro z outside
    have notCaller : z≠Bparent-1 :=by omega
    have outsideOld : z<Bparent ∨ Bparent+4<z :=by omega
    exact (sameB z notCaller).trans (awayB z outsideOld)

end TwoTapes.Physical.Preparation
