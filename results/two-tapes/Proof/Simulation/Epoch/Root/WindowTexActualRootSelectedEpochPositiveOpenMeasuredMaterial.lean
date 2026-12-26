module
public import WindowTexActualRootSelectedEpochPositiveOpenBankMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

private theorem texActualRootEpochPositiveOpenClockPositive (p n q : Nat) : 0<p+(4*n+1)+q :=by omega

/-- The actual global-ABI positiveOpen bank: master was already
doubled by the existing growRuler12 bank; this bank physically
grows the old unary exponent, then runs the actual home-ready
loader from the same attained D0/A0. Its terminal is exactly
the chosen fixed bank's stop. The separate growHeader4 next
launches on the freshly grown header. -/
theorem texActualRootSelectedEpochPositiveOpenMeasuredMaterial {perm guides base p h k g : Nat}
    (ha0 : 0<(TexActualEpochBaseAMaterial perm guides)) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)) (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base)))
    (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool)) (last : Fin k)
    (c : Configuration 5 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)))
    (N s : Nat) (positive : 0<N) (entry : c.state=0) (origin : c.headA=0)
    (center : Fin k→Int) (symbol : Fin k→Int→Fin g)
    (minCenter : ∀ j,-Int.ofNat (N-1)≤center j) (maxCenter : ∀ j,center j≤Int.ofNat (N-1))
    (physical : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ∀ j,
      texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (c.tapeA z) j=(symbol j z,decide (z=center j)))
    (chart : ∀ i<N,let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (c.tapeB (c.headB+Int.ofNat i));
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=N))
    (oldHeader : ∀ i,0<i → i≤s → let w:=c.tapeB (c.headB-Int.ofNat i);
      let code:=texActualRootUnaryHeaderReadMaterial hr hg w
      texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg) w=true ∧
      rulerLowBit (texHeaderFlags hd code)=decide (i=s) ∧ rulerHighBit (texHeaderFlags hd code)=decide (i=1))
    (empty : s=0 → texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg) (c.tapeB (c.headB-1))=false)
    (ownsA ownsB writesA writesB : Int→Prop)
    (grantA : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z ∧ writesA z)
    (grantB : ∀ i≤4*N,ownsB (c.headB+Int.ofNat i) ∧ writesB (c.headB+Int.ofNat i))
    (grantHeader : ∀ i≤s+1,ownsB (c.headB-Int.ofNat i))
    (writeOld : 0<s → writesB (c.headB-Int.ofNat s)) (writeNew : writesB (c.headB-Int.ofNat (s+1))) :
    let H:=texActualRootSelectedPositiveHomeReadyBankMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG D E last
    let P:=texActualRootSelectedEpochPositiveOpenBankMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG D E last
    let seed:=phaseSpliceOldCfg H.count c
    let gr:=texEpochRecordGuidePos hg
    let read:=texActualSharedUnitLaneMaterial hp hd hh hr gr E
    ∃ loadPaid homePaid,loadPaid≤43*N+5+(k*(20*N+4)+(16*N+3)) ∧ homePaid≤3*N+2 ∧
      let paid:=(2*s+2)+(loadPaid+(4*N+1)+homePaid)
      seed.state=P.entry ∧ TexEpochMeasuredBankCut P.table seed paid P.stop ownsA ownsB ∧
      paid≤(2*s+2)+(43*N+5+(k*(20*N+4)+(16*N+3))+5*N+(3*N+2)) ∧
      let out:=run P.table seed paid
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
  intro H P seed gr read
  let Header:=texActualRootUnaryHeaderGrowthTableMaterial (a:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
    (texActualRootSelectedHeaderWriterMaterial hd hr hg)
  let headerWrite:=fun z=>writesB z ∧ z<c.headB
  have park : ownsA c.headA:=by
    rw [origin]
    have nn : 0≤Int.ofNat N:=Int.natCast_nonneg N
    exact (grantA 0 (by omega) (by omega)).1
  have writeOld' (hs : 0<s) : headerWrite (c.headB-Int.ofNat s):=by
    have pos : (0:Int)<Int.ofNat s:=Int.ofNat_lt.mpr hs
    exact ⟨writeOld hs,by omega⟩
  have writeNew' : headerWrite (c.headB-Int.ofNat (s+1)):=by
    have pos : (0:Int)<Int.ofNat (s+1):=Int.ofNat_lt.mpr (Nat.succ_pos _)
    exact ⟨writeNew,by omega⟩
  obtain ⟨first,xA,xB,xTapeA,xHeader,_keep,xFence⟩:=texActualRootSelectedUnaryHeaderGrowthMaterial hd hr hg c entry s oldHeader empty
    ownsA ownsB headerWrite park grantHeader writeOld' writeNew'
  let p0:=2*s+2
  let x:=run Header c p0
  let d:=phaseSpliceView (0:Fin 2) x
  have dA : d.headA=c.headA:=xA
  have dB : d.headB=c.headB:=xB
  have dTapeA : d.tapeA=c.tapeA:=xTapeA
  have dMaster (i : Nat) (hi : i<N) : let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (d.tapeB (d.headB+Int.ofNat i));
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=N):=by
    rw [dB]
    have nn : 0≤Int.ofNat i:=Int.natCast_nonneg i
    have no : ¬headerWrite (c.headB+Int.ofNat i):=fun q=>by have h:=q.2; omega
    have eq : d.tapeB (c.headB+Int.ofNat i)=c.tapeB (c.headB+Int.ofNat i):=xFence _ no
    rw [eq]
    exact chart i hi
  obtain ⟨loadPaid,homePaid,loadBound,homeBound,second,homeBoundTotal,yA,yB,yPerm,yGuide,_tag,yColumns,yMaster,yHeader⟩:=
    texActualRootSelectedPositiveHomeReadyMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG D E last d N positive rfl (dA.trans origin)
      center symbol minCenter maxCenter (fun z lo hi j=>by rw [dTapeA]; exact physical z lo hi j)
      dMaster ownsA ownsB writesA writesB grantA (fun i hi=>by rw [dB]; exact grantB i hi)
  let q0:=loadPaid+(4*N+1)+homePaid
  have qpos : 0<q0:=texActualRootEpochPositiveOpenClockPositive loadPaid N homePaid
  have secondCut : TexEpochMeasuredBankCut H.table (phaseSpliceView H.entry x) q0 H.stop ownsA ownsB:=second
  obtain ⟨cut,lastEq⟩:=texEpochMeasuredBankAppend Header H.table c p0 q0 4 H.entry H.stop ownsA ownsB first secondCut qpos
  let y:=run H.table (phaseSpliceView H.entry x) q0
  let out:=run P.table seed (p0+q0)
  have final : out=phaseSpliceNewCfg 5 y:=lastEq
  have outA : out.tapeA=y.tapeA:=congrArg (fun q=>q.tapeA) final
  have outB : out.tapeB=y.tapeB:=congrArg (fun q=>q.tapeB) final
  have seedEntry : seed.state=P.entry:=congrArg (phaseSpliceOldMode H.count) entry
  refine ⟨loadPaid,homePaid,loadBound,homeBound,seedEntry,cut,Nat.add_le_add (Nat.le_refl _) homeBoundTotal,
    (congrArg (fun q=>q.headA) final).trans yA,(congrArg (fun q=>q.headB) final).trans (yB.trans dB),?_,?_,?_,?_,?_⟩
  · intro i hi bound
    let z:=c.headB-Int.ofNat i
    change texActualSharedUnitTokenMaterial hr gr (out.tapeB z)=true ∧
      rulerLowBit (texHeaderFlags hd (texActualRootUnaryHeaderReadMaterial hr hg (out.tapeB z)))=decide (i=s+1) ∧
      rulerHighBit (texHeaderFlags hd (texActualRootUnaryHeaderReadMaterial hr hg (out.tapeB z)))=decide (i=1)
    rw [outB]
    have digitEq:=yHeader z
    have tok : texActualSharedUnitTokenMaterial hr gr (y.tapeB z)=texActualSharedUnitTokenMaterial hr gr (d.tapeB z):=congrArg Prod.fst digitEq
    have flags : texHeaderFlags hd (texActualRootUnaryHeaderReadMaterial hr hg (y.tapeB z))=
      texHeaderFlags hd (texActualRootUnaryHeaderReadMaterial hr hg (d.tapeB z)):=congrArg Prod.snd digitEq
    have f:=xHeader i hi bound
    exact ⟨tok.trans f.1,(congrArg rulerLowBit flags).trans f.2.1,(congrArg rulerHighBit flags).trans f.2.2⟩
  · intro z
    change texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (out.tapeA z)=_
    rw [outA]
    have eq:=yPerm z
    rw [dTapeA] at eq
    exact eq
  · intro z lo hi j
    change texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (out.tapeA z) j=_
    rw [outA]
    exact yGuide z lo hi j
  · intro i hi
    change (∀ j,read (out.tapeB (c.headB+Int.ofNat i)) j=(symbol j (center j-2*Int.ofNat N+Int.ofNat i),decide (i=2*N))) ∧
      texEpochRecordLeftRead hg (out.tapeB (c.headB+Int.ofNat i))=decide (i=0) ∧
      (∀ j : Fin (k+1),texEpochLaneGuideRead D hg (out.tapeB (c.headB+Int.ofNat i)) j=false) ∧
      texActualEpochRootRecordEndReadMaterial hd hh hr hg (out.tapeB (c.headB+Int.ofNat i))=(if i=4*N then (1:Fin 2) else 0)
    rw [outB]
    have f:=yColumns i hi
    rw [dB] at f
    exact f
  · intro i hi
    change (let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (out.tapeB (c.headB+Int.ofNat i));
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=N))
    rw [outB]
    have f:=yMaster i hi
    rw [dB] at f
    exact f

end TwoTapes.Physical.Preparation
