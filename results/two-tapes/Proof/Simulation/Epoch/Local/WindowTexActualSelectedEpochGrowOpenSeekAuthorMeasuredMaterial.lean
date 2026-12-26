module
public import WindowTexActualRootSelectedEpochGrowRulerMaterial
public import WindowTexActualRootMeasuredExteriorMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualRootSelectedEpochPositiveOpenMeasuredMaterial
public import WindowTexActualSelectedPositiveSeekAuthorMeasuredMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The original native growRuler12 bank, additionally
measured under its actual nonnegative B head lease. The
persisted unary exponent header lies strictly left of D0
and is untouched at every paid prefix. No new table. -/
theorem texActualRootSelectedGrowRulerWithHeaderExteriorMaterial {a base p h : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hp : 0<p)
    (hbase : 0<base) (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base)))
    (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (c : Configuration 2 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)))
    (N : Nat) (positive : 0<N) (entry : c.state=0)
    (chart : ∀ i<N,let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (c.tapeB (c.headB+Int.ofNat i));
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=N))
    (ownsA ownsB writesA writesB : Int→Prop)
    (grantA : ∀ i<N,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (grantB : ∀ i<2*N,ownsB (c.headB+Int.ofNat i) ∧ writesB (c.headB+Int.ofNat i)) :
    let T:=texActualRootSelectedEpochGrowRulerTableMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hr hg
    let seed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 c))
    let R:=run T seed
    let paid:=(N+N)+(rulerDoubleCost N)+1
    let out:=R paid
    let master:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg
    TexEpochMeasuredBankCut T seed paid 11 ownsA ownsB ∧
    out.headA=c.headA ∧ out.headB=c.headB ∧
    (∀ i<2*N,let w:=master (out.tapeB (c.headB+Int.ofNat i));
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=2*N)) ∧
    (∀ t≤paid,∀ z,texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp ((R t).tapeA z)=
      texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp (c.tapeA z) ∧
      unitRulerOld hbase (master ((R t).tapeB z))=unitRulerOld hbase (master (c.tapeB z))) ∧
    (∀ t≤paid,∀ z,z<c.headB → (R t).tapeB z=c.tapeB z) ∧
    paid=7*N+2 :=by
  intro T seed R paid out master
  let localB:=fun z=>ownsB z ∧ c.headB≤z
  have masterLease (i : Nat) (hi : i<2*N) : localB (c.headB+Int.ofNat i) ∧ writesB (c.headB+Int.ofNat i):=
    ⟨⟨(grantB i hi).1,by have z : 0≤Int.ofNat i:=Int.natCast_nonneg i; omega⟩,(grantB i hi).2⟩
  obtain ⟨first,xA,xB,xChart,xHeld,xBill⟩:=texActualRootSelectedEpochGrowRulerMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hr hg c N positive entry chart
    ownsA localB writesA writesB grantA masterLease
  have localCut : TexEpochMeasuredBankCut T seed paid 11 ownsA localB:=first
  have cut : TexEpochMeasuredBankCut T seed paid 11 ownsA ownsB:=
    ⟨localCut.first,localCut.hit,fun t ht=>⟨(localCut.visited t ht).1,(localCut.visited t ht).2.1⟩⟩
  refine ⟨cut,xA,xB,xChart,xHeld,?_,xBill⟩
  intro t ht z neg
  exact texActualRootMeasuredBExteriorMaterial T seed paid 11 ownsA localB localCut t ht z
    (fun h=>by have bound:=h.2; omega)

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual selected positive epoch begins with the old root
permanent tapes and true persistent master/header. The real
growRuler12 bank doubles N and preserves all permanent A and
strictly negative old B header bytes. At its exact reached
output, the actual positive header increment+loader bank
produces the new header and full current stationary record.
Both real local cuts are kept; their global dispatch ticks
are the separate existing named bank seams. -/
theorem texActualSelectedEpochGrowThenPositiveOpenMeasuredMaterial {perm guides base p h k g : Nat}
    (ha0 : 0<(TexActualEpochBaseAMaterial perm guides)) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)) (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hbase : 0<base) (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base)))
    (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool)) (last : Fin k)
    (c : Configuration 2 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)))
    (oldN s : Nat) (positive : 0<oldN) (entry : c.state=0) (origin : c.headA=0)
    (center : Fin k→Int) (symbol : Fin k→Int→Fin g)
    (minCenter : ∀ j,-Int.ofNat (2*oldN-1)≤center j) (maxCenter : ∀ j,center j≤Int.ofNat (2*oldN-1))
    (physical : ∀ z,(-3:Int)*Int.ofNat (2*oldN)≤z → z≤3*Int.ofNat (2*oldN) → ∀ j,
      texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (c.tapeA z) j=(symbol j z,decide (z=center j)))
    (chart : ∀ i<oldN,let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (c.tapeB (c.headB+Int.ofNat i));
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=oldN))
    (oldHeader : ∀ i,0<i → i≤s → let w:=c.tapeB (c.headB-Int.ofNat i);
      let code:=texActualRootUnaryHeaderReadMaterial hr hg w
      texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg) w=true ∧
      rulerLowBit (texHeaderFlags hd code)=decide (i=s) ∧ rulerHighBit (texHeaderFlags hd code)=decide (i=1))
    (empty : s=0 → texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg) (c.tapeB (c.headB-1))=false)
    (ownsA ownsB writesA writesB : Int→Prop)
    (grantA : ∀ z,(-3:Int)*Int.ofNat (2*oldN)≤z → z≤3*Int.ofNat (2*oldN) → ownsA z ∧ writesA z)
    (grantB : ∀ i≤4*(2*oldN),ownsB (c.headB+Int.ofNat i) ∧ writesB (c.headB+Int.ofNat i))
    (grantHeader : ∀ i≤s+1,ownsB (c.headB-Int.ofNat i))
    (writeOld : 0<s → writesB (c.headB-Int.ofNat s)) (writeNew : writesB (c.headB-Int.ofNat (s+1))) :
    let N:=2*oldN
    let A:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)
    let B:=TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)
    let G:=texActualRootSelectedEpochGrowRulerTableMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hr hg
    let growSeed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 c))
    let growPaid:=(oldN+oldN)+(rulerDoubleCost oldN)+1
    let growOut:=run G growSeed growPaid
    let c5 : Configuration 5 A B:=⟨0,growOut.tapeA,growOut.tapeB,growOut.headA,growOut.headB⟩
    let H:=texActualRootSelectedPositiveHomeReadyBankMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG D E last
    let P:=texActualRootSelectedEpochPositiveOpenBankMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG D E last
    let posSeed:=phaseSpliceOldCfg H.count c5
    let gr:=texEpochRecordGuidePos hg
    let read:=texActualSharedUnitLaneMaterial hp hd hh hr gr E
    TexEpochMeasuredBankCut G growSeed growPaid 11 ownsA ownsB ∧ growPaid=7*oldN+2 ∧
    ∃ loadPaid homePaid,loadPaid≤43*N+5+(k*(20*N+4)+(16*N+3)) ∧ homePaid≤3*N+2 ∧
      let paid:=(2*s+2)+(loadPaid+(4*N+1)+homePaid)
      posSeed.state=P.entry ∧ TexEpochMeasuredBankCut P.table posSeed paid P.stop ownsA ownsB ∧
      paid≤(2*s+2)+(43*N+5+(k*(20*N+4)+(16*N+3))+5*N+(3*N+2)) ∧
      let out:=run P.table posSeed paid
      out.headA=0 ∧ out.headB=c.headB ∧
      (∀ i,0<i → i≤s+1 → let w:=out.tapeB (c.headB-Int.ofNat i);
        let code:=texActualRootUnaryHeaderReadMaterial hr hg w
        texActualSharedUnitTokenMaterial hr gr w=true ∧ rulerLowBit (texHeaderFlags hd code)=decide (i=s+1) ∧
        rulerHighBit (texHeaderFlags hd code)=decide (i=1)) ∧
      (∀ z,texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (out.tapeA z)=
        texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (c.tapeA z)) ∧
      (∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ∀ j,
        texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (out.tapeA z) j=decide (z=center j-2*Int.ofNat N)) ∧
      (∀ i≤4*N,let z:=c.headB+Int.ofNat i;
        (∀ j,read (out.tapeB z) j=(symbol j (center j-2*Int.ofNat N+Int.ofNat i),decide (i=2*N))) ∧
        texEpochRecordLeftRead hg (out.tapeB z)=decide (i=0) ∧
        (∀ j : Fin (k+1),texEpochLaneGuideRead D hg (out.tapeB z) j=false) ∧
        texActualEpochRootRecordEndReadMaterial hd hh hr hg (out.tapeB z)=(if i=4*N then (1:Fin 2) else 0)) ∧
      (∀ i<N,let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (out.tapeB (c.headB+Int.ofNat i));
        rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=N)) :=by
  intro N A B G growSeed growPaid growOut c5 H P posSeed gr read
  have grantGrowA (i : Nat) (hi : i<oldN) : ownsA (c.headA+Int.ofNat i)∧writesA (c.headA+Int.ofNat i) :=by
    rw [origin]
    have lower : 0≤Int.ofNat i:=Int.natCast_nonneg _
    have hi' : Int.ofNat i<Int.ofNat oldN:=Int.ofNat_lt.mpr hi
    have eq : Int.ofNat (2*oldN)=2*Int.ofNat oldN:=by simp
    apply grantA <;> omega
  have grantGrowB (i : Nat) (hi : i<2*oldN) : ownsB (c.headB+Int.ofNat i)∧writesB (c.headB+Int.ofNat i) :=
    grantB i (by omega)
  obtain ⟨growCut,growA,growB,master,held,negative,clock⟩:=
    texActualRootSelectedGrowRulerWithHeaderExteriorMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hr hg c oldN positive entry chart
      ownsA ownsB writesA writesB grantGrowA grantGrowB
  have c5A : c5.headA=0 :=growA.trans origin
  have c5B : c5.headB=c.headB :=growB
  have permSame (z : Int) : texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (c5.tapeA z)=
      texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (c.tapeA z) :=
    congrArg (texActualEpochPermanentReadMaterial EP) ((held growPaid le_rfl z).1)
  have rawLeft (i : Nat) (hi : 0<i) : c5.tapeB (c5.headB-Int.ofNat i)=c.tapeB (c.headB-Int.ofNat i) :=by
    rw [c5B]
    have pos : (0:Int)<Int.ofNat i:=Int.ofNat_lt.mpr hi
    exact negative growPaid le_rfl _ (by omega)
  have previous (i : Nat) (hi : 0<i) (bound : i≤s) : let w:=c5.tapeB (c5.headB-Int.ofNat i)
      let code:=texActualRootUnaryHeaderReadMaterial hr hg w
      texActualSharedUnitTokenMaterial hr gr w=true ∧ rulerLowBit (texHeaderFlags hd code)=decide (i=s) ∧
        rulerHighBit (texHeaderFlags hd code)=decide (i=1) :=by
    change _ ∧ _ ∧ _
    rw [rawLeft i hi]
    exact oldHeader i hi bound
  have emptyOld (hs : s=0) : texActualSharedUnitTokenMaterial hr gr (c5.tapeB (c5.headB-1))=false :=by
    have eq:=rawLeft 1 (by omega)
    exact (congrArg (texActualSharedUnitTokenMaterial hr gr) eq).trans (empty hs)
  have masterNext (i : Nat) (hi : i<N) : let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (c5.tapeB (c5.headB+Int.ofNat i))
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=N) :=by
    change _ ∧ _
    rw [c5B]
    exact master i hi
  have measured:=texActualRootSelectedEpochPositiveOpenMeasuredMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG D E last
    c5 N s (by dsimp [N]; omega) rfl c5A center symbol minCenter maxCenter
    (fun z lo hi j=>by rw [permSame z]; exact physical z lo hi j)
    masterNext previous emptyOld ownsA ownsB writesA writesB grantA
    (fun i hi=>by rw [c5B]; exact grantB i hi)
    (fun i hi=>by rw [c5B]; exact grantHeader i hi)
    (fun hs=>by rw [c5B]; exact writeOld hs)
    (by rw [c5B]; exact writeNew)
  obtain ⟨loadPaid,homePaid,loadBound,homeBound,fields⟩:=measured
  refine ⟨growCut,clock,loadPaid,homePaid,loadBound,homeBound,?_⟩
  intro paid
  obtain ⟨seedAt,cut,paidBound,homeA,homeB,header,perm,guide,cols,masterFinal⟩:=fields
  refine ⟨seedAt,cut,paidBound,homeA,homeB.trans c5B,?_,?_,guide,?_,?_⟩
  · intro i hi bound
    rw [←c5B]
    exact header i hi bound
  · intro z
    exact (perm z).trans (permSame z)
  · intro i hi
    rw [←c5B]
    exact cols i hi
  · intro i hi
    rw [←c5B]
    exact masterFinal i hi

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Four actual selected local physical cuts on consecutive
output tapes/heads: persistent master growth, positive opener,
header seek and caller author. Each paid cut is on the literal
previous output. The local tapes carry genuine header, record,
permanent/guide and master charts all the way through author.
This is the smaller physical-only precursor to global named-bank
mount, kept separate from Work and recursive I1 adaptation. -/
theorem texActualSelectedEpochGrowOpenSeekAuthorMeasuredMaterial {perm guides base p h k g : Nat}
    (ha0 : 0<(TexActualEpochBaseAMaterial perm guides)) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)) (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hbase : 0<base) (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base)))
    (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool)) (last : Fin k)
    (c : Configuration 2 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)))
    (oldN s : Nat) (positive : 0<oldN) (entry : c.state=0) (origin : c.headA=0)
    (center : Fin k→Int) (symbol : Fin k→Int→Fin g)
    (minCenter : ∀ j,-Int.ofNat (2*oldN-1)≤center j) (maxCenter : ∀ j,center j≤Int.ofNat (2*oldN-1))
    (physical : ∀ z,(-3:Int)*Int.ofNat (2*oldN)≤z → z≤3*Int.ofNat (2*oldN) → ∀ j,
      texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (c.tapeA z) j=(symbol j z,decide (z=center j)))
    (chart : ∀ i<oldN,let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (c.tapeB (c.headB+Int.ofNat i));
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=oldN))
    (oldHeader : ∀ i,0<i → i≤s → let w:=c.tapeB (c.headB-Int.ofNat i);
      let code:=texActualRootUnaryHeaderReadMaterial hr hg w
      texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg) w=true ∧
      rulerLowBit (texHeaderFlags hd code)=decide (i=s) ∧ rulerHighBit (texHeaderFlags hd code)=decide (i=1))
    (empty : s=0 → texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg) (c.tapeB (c.headB-1))=false)
    (ownsA ownsB writesA writesB : Int→Prop)
    (grantA : ∀ z,(-3:Int)*Int.ofNat (2*oldN)≤z → z≤3*Int.ofNat (2*oldN) → ownsA z ∧ writesA z)
    (grantB : ∀ i≤4*(2*oldN),ownsB (c.headB+Int.ofNat i) ∧ writesB (c.headB+Int.ofNat i))
    (grantHeader : ∀ i≤s+1,ownsB (c.headB-Int.ofNat i))
    (writeOld : 0<s → writesB (c.headB-Int.ofNat s)) (writeNew : writesB (c.headB-Int.ofNat (s+1)))
    (callerOwn : ownsB (c.headB-Int.ofNat (s+2))) (callerWrite : writesB (c.headB-Int.ofNat (s+2))) :
    let N:=2*oldN
    let A:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)
    let B:=TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)
    let G:=texActualRootSelectedEpochGrowRulerTableMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hr hg
    let growSeed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 c))
    let growPaid:=(oldN+oldN)+(rulerDoubleCost oldN)+1
    let growOut:=run G growSeed growPaid
    let c5 : Configuration 5 A B:=⟨0,growOut.tapeA,growOut.tapeB,growOut.headA,growOut.headB⟩
    let H:=texActualRootSelectedPositiveHomeReadyBankMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG D E last
    let P:=texActualRootSelectedEpochPositiveOpenBankMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG D E last
    let posSeed:=phaseSpliceOldCfg H.count c5
    let gr:=texEpochRecordGuidePos hg
    let read:=texActualSharedUnitLaneMaterial hp hd hh hr gr E
    TexEpochMeasuredBankCut G growSeed growPaid 11 ownsA ownsB ∧ growPaid=7*oldN+2 ∧
    ∃ loadPaid homePaid,loadPaid≤43*N+5+(k*(20*N+4)+(16*N+3)) ∧ homePaid≤3*N+2 ∧
      let openPaid:=(2*s+2)+(loadPaid+(4*N+1)+homePaid)
      let posOut:=run P.table posSeed openPaid
      let seekCfg : Configuration 2 A B:=⟨0,posOut.tapeA,posOut.tapeB,posOut.headA,posOut.headB⟩
      let seekSeed:=phaseSpliceOldCfg 2 seekCfg
      let seekTable:=texActualRootHeaderSeekLaunchTableMaterial (a:=A) (texActualRootSelectedHeaderWriterMaterial hd hr hg)
      let seekPaid:=1+(s+1)
      let seekOut:=run seekTable seekSeed seekPaid
      let authSeed : Configuration 3 A B:=⟨0,seekOut.tapeA,seekOut.tapeB,seekOut.headA,seekOut.headB⟩
      let authTable:=texActualEpochRootCallerAuthorTableMaterial (a:=A) hd hr gr
      let authOut:=run authTable authSeed 2
      let W:=texChildHeaderPackedWriter hd
      posSeed.state=P.entry ∧ TexEpochMeasuredBankCut P.table posSeed openPaid P.stop ownsA ownsB ∧
      TexEpochMeasuredBankCut seekTable seekSeed seekPaid 3 ownsA ownsB ∧ TexEpochMeasuredBankCut authTable authSeed 2 2 ownsA ownsB ∧
      authOut.headA=0 ∧ authOut.headB=c.headB-Int.ofNat (s+1) ∧
      (∀ i,0<i → i≤s+1 → let w:=authOut.tapeB (c.headB-Int.ofNat i);
        let code:=texActualRootUnaryHeaderReadMaterial hr hg w
        texActualSharedUnitTokenMaterial hr gr w=true ∧ rulerLowBit (texHeaderFlags hd code)=decide (i=s+1) ∧
        rulerHighBit (texHeaderFlags hd code)=decide (i=1)) ∧
      (∀ z,texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (authOut.tapeA z)=
        texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (c.tapeA z)) ∧
      (∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ∀ j,
        texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (authOut.tapeA z) j=decide (z=center j-2*Int.ofNat N)) ∧
      (∀ i≤4*N,let z:=c.headB+Int.ofNat i;
        (∀ j,read (authOut.tapeB z) j=(symbol j (center j-2*Int.ofNat N+Int.ofNat i),decide (i=2*N))) ∧
        texEpochRecordLeftRead hg (authOut.tapeB z)=decide (i=0) ∧
        (∀ j : Fin (k+1),texEpochLaneGuideRead D hg (authOut.tapeB z) j=false) ∧
        texActualEpochRootRecordEndReadMaterial hd hh hr hg (authOut.tapeB z)=(if i=4*N then (1:Fin 2) else 0)) ∧
      (∀ i<N,let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (authOut.tapeB (c.headB+Int.ofNat i));
        rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=N)) ∧
      W.token (unitRulerOld hr (stationarySlotOld gr (authOut.tapeB authOut.headB)))=true ∧
      texActualLaneGuideCallerCode gr (authOut.tapeB (authOut.headB-1))=0 ∧
      W.token (unitRulerOld hr (stationarySlotOld gr (authOut.tapeB (authOut.headB-1))))=false ∧
      W.first (unitRulerOld hr (stationarySlotOld gr (authOut.tapeB (authOut.headB-1))))=false ∧
      W.last (unitRulerOld hr (stationarySlotOld gr (authOut.tapeB (authOut.headB-1))))=false :=by
  intro N A B G growSeed growPaid growOut c5 H P posSeed gr read
  have grown:=texActualSelectedEpochGrowThenPositiveOpenMeasuredMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg EP EG D E last
    c oldN s positive entry origin center symbol minCenter maxCenter physical chart oldHeader empty ownsA ownsB writesA writesB grantA grantB grantHeader writeOld writeNew
  obtain ⟨growCut,growClock,loadPaid,homePaid,loadBound,homeBound,fields⟩:=grown
  refine ⟨growCut,growClock,loadPaid,homePaid,loadBound,homeBound,?_⟩
  intro openPaid posOut seekCfg seekSeed seekTable seekPaid seekOut authSeed authTable authOut W
  obtain ⟨posAt,posCut,_posBound,posA,posB,posHeader,posPerm,posGuide,posCols,posMaster⟩:=fields
  have seekHeader (i : Nat) (hi : 0<i) (bound : i≤s+1) : let w:=seekCfg.tapeB (seekCfg.headB-Int.ofNat i)
      texActualSharedUnitTokenMaterial hr gr w=true ∧ rulerLowBit (texHeaderFlags hd (texActualRootUnaryHeaderReadMaterial hr hg w))=decide (i=s+1) ∧
        rulerHighBit (texHeaderFlags hd (texActualRootUnaryHeaderReadMaterial hr hg w))=decide (i=1) :=by
    have pose : seekCfg.headB=c.headB :=posB
    change _ ∧ _ ∧ _
    rw [pose]
    exact posHeader i hi bound
  have seekPark : ownsA seekCfg.headA :=by
    have pose : seekCfg.headA=0 :=posA
    rw [pose]
    have nonneg : (0:Int)≤Int.ofNat (2*oldN):=Int.natCast_nonneg _
    have lo : (-3:Int)*Int.ofNat (2*oldN)≤0:=mul_nonpos_of_nonpos_of_nonneg (by decide) nonneg
    have hi : 0≤3*Int.ofNat (2*oldN):=mul_nonneg (by decide) nonneg
    exact (grantA 0 lo hi).1
  have seekGrant (i : Nat) (hi : i≤s+1+1) : ownsB (seekCfg.headB-Int.ofNat i) :=by
    have pose : seekCfg.headB=c.headB :=posB
    rw [pose]
    by_cases old:i≤s+1
    · exact grantHeader i old
    · have eq : i=s+2 :=by omega
      rw [eq]; exact callerOwn
  have seekWrite : writesB (seekCfg.headB-Int.ofNat (s+1+1)) :=by
    have pose : seekCfg.headB=c.headB :=posB
    rw [pose]
    exact callerWrite
  have auth:=texActualSelectedPositiveSeekAuthorMeasuredMaterial hd hr hg seekCfg rfl (s+1) (Nat.succ_pos _) seekHeader ownsA ownsB writesB seekPark seekGrant seekWrite
  obtain ⟨seekCut,authCut,authA,authB,authTapeA,authOther,authHeader,authToken,code,noToken,noFirst,noLast⟩:=auth
  have outA : authOut.headA=0 :=authA.trans posA
  have outB : authOut.headB=c.headB-Int.ofNat (s+1) :=by
    have h : authOut.headB=seekCfg.headB-Int.ofNat (s+1) :=authB
    rw [show seekCfg.headB=c.headB from posB] at h
    exact h
  have totalB (z : Int) (off : z≠c.headB-Int.ofNat (s+2)) : authOut.tapeB z=posOut.tapeB z :=by
    apply authOther
    rw [show seekCfg.headB=c.headB from posB]
    exact off
  have slotOff (i : Nat) : c.headB+Int.ofNat i≠c.headB-Int.ofNat (s+2) :=by
    have nonneg : (0:Int)≤Int.ofNat i:=Int.natCast_nonneg i
    have pos : (0:Int)<Int.ofNat (s+2):=Int.ofNat_lt.mpr (Nat.zero_lt_succ (s+1))
    exact ne_of_gt (lt_of_lt_of_le (sub_lt_self _ pos) (le_add_of_nonneg_right nonneg))
  refine ⟨posAt,posCut,seekCut,authCut,outA,outB,?_,?_,?_,?_,?_,authToken,code,noToken,noFirst,noLast⟩
  · intro i hi bound
    change _ ∧ _ ∧ _
    rw [←posB]
    exact authHeader i hi bound
  · intro z
    have same : authOut.tapeA=posOut.tapeA :=authTapeA
    rw [same]
    exact posPerm z
  · intro z lo hi j
    have same : authOut.tapeA=posOut.tapeA :=authTapeA
    rw [same]
    exact posGuide z lo hi j
  · intro i hi
    dsimp only
    have chartEq : authOut.tapeB (c.headB+Int.ofNat i)=posOut.tapeB (c.headB+Int.ofNat i):=totalB _ (slotOff i)
    rw [chartEq]
    exact posCols i hi
  · intro i hi
    dsimp only
    have chartEq : authOut.tapeB (c.headB+Int.ofNat i)=posOut.tapeB (c.headB+Int.ofNat i):=totalB _ (slotOff i)
    rw [chartEq]
    exact posMaster i hi

end TwoTapes.Physical.Preparation
