module
public import WindowTexActualRootSelectedEpochFreshBMaterial
public import WindowTexActualRootBoundedAClearStaticMaterial
public import WindowTexActualRootSelectedPermanentGuideFieldsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- True selected positive root prefix: fresh B guide plane,
followed by a physically inclusive clearing of all independent
A alignment guide bits, using the retained protected B master.
No stale guide assumption is needed. -/
def texActualRootSelectedPositiveFreshPrefixTableMaterial {perm guides base p h k : Nat}
    (ha0 : 0<(TexActualEpochBaseAMaterial perm guides)) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)) (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base)))
    (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (EG : Fin guides≃(Fin k→Bool)) (D : (Fin (k+1)→Bool)≃Fin h) :
    Table 54 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)) :=
    let U:=texActualRootSelectedEpochFreshBTableMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg D
    let low:=fun w=>rulerLowBit (unitRulerBits (texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg w))
    let high:=fun w=>rulerHighBit (unitRulerBits (texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg w))
    let put:=fun w=>texActualRootSelectedGuidePutMaterial ha0 hN hw ha hA hp EG w (fun _=>false)
    let V:=texActualRootBoundedAClearTableMaterial low high put
    phaseSpliceTable U V 13 0

theorem texActualRootSelectedPositiveFreshPrefixMaterial {perm guides base p h k g : Nat}
    (ha0 : 0<(TexActualEpochBaseAMaterial perm guides)) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)) (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base)))
    (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool)) (D : (Fin (k+1)→Bool)≃Fin h)
    (c : Configuration 2 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base))) (N : Nat) (positive : 0<N) (entry : c.state=0) (origin : c.headA=0)
    (chart : ∀ i<N,let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (c.tapeB (c.headB+Int.ofNat i));
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=N))
    (ownsA ownsB writesA writesB : Int→Prop)
    (grantA : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z ∧ writesA z)
    (grantB : ∀ i≤4*N,ownsB (c.headB+Int.ofNat i) ∧ writesB (c.headB+Int.ofNat i)) :
    let T:=texActualRootSelectedPositiveFreshPrefixTableMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EG D
    let c0:=phaseSpliceOldCfg 10 (phaseSpliceOldCfg 2 c)
    let seed:=phaseSpliceOldCfg 40 c0
    let paid:=(N+N)+(11*N+2)+(4*N+(6*N+1)+6*N)
    let out:=run T seed paid
    let gr:=texEpochRecordGuidePos hg
    TexEpochMeasuredBankCut T seed paid 53 ownsA ownsB ∧
    out.headA=(-3:Int)*Int.ofNat N ∧ out.headB=c.headB ∧
    (∀ z,texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (out.tapeA z)=
      texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (c.tapeA z)) ∧
    (∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ∀ j,
      texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (out.tapeA z) j=false) ∧
    (∀ z,stationarySlotOld gr (out.tapeB z)=stationarySlotOld gr (c.tapeB z)) ∧
    (∀ i≤4*N,texEpochRecordLeftRead hg (out.tapeB (c.headB+Int.ofNat i))=decide (i=0) ∧
      texEpochLaneGuideRead D hg (out.tapeB (c.headB+Int.ofNat i)) (Fin.last k)=decide (i=4*N) ∧
      ∀ j : Fin (k+1),j≠Fin.last k → texEpochLaneGuideRead D hg (out.tapeB (c.headB+Int.ofNat i)) j=false) ∧
    (∀ i<N,let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (out.tapeB (c.headB+Int.ofNat i));
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=N)) ∧
    paid=29*N+3 :=by
  intro T c0 seed paid out gr
  let U:=texActualRootSelectedEpochFreshBTableMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg D
  let low:=fun w=>rulerLowBit (unitRulerBits (texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg w))
  let high:=fun w=>rulerHighBit (unitRulerBits (texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg w))
  let put:=fun w=>texActualRootSelectedGuidePutMaterial ha0 hN hw ha hA hp EG w (fun _=>false)
  let V:=texActualRootBoundedAClearTableMaterial low high put
  have nonneg : 0≤Int.ofNat N:=Int.natCast_nonneg N
  have grantScratch (i : Nat) (hi : i<N) : ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i):=by
    rw [origin]
    have cap : Int.ofNat i≤Int.ofNat N:=Int.ofNat_le.mpr (Nat.le_of_lt hi)
    have zero : 0≤Int.ofNat i:=Int.natCast_nonneg i
    exact grantA _ (by omega) (by omega)
  obtain ⟨first,xA,xB,xFields,xGuide,xMaster,firstBill⟩:=
    texActualRootSelectedEpochFreshBMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg D c N positive entry chart
      ownsA ownsB writesA writesB grantScratch grantB
  let p0:=(N+N)+(11*N+2)
  let x:=run U c0 p0
  let d:=phaseSpliceView (0:Fin 2) x
  have dA : d.headA=c.headA:=xA
  have dB : d.headB=c.headB:=xB
  have dChart (i : Nat) (hi : i<N) : let w:=d.tapeB (d.headB+Int.ofNat i);
      low w=decide (i=0) ∧ high w=decide (i+1=N):=by
    rw [dB]
    exact xMaster i hi
  obtain ⟨second,yA,yB,yHeldB,yWritten,secondBill⟩:=
    texActualRootBoundedAClearNamedMaterial low high put d N positive rfl (dA.trans origin) dChart
      ownsA ownsB writesA grantA (fun i hi=>by rw [dB]; exact (grantB i (by omega)).1)
  let q0:=4*N+(6*N+1)+6*N
  have secondCut : TexEpochMeasuredBankCut V (phaseSpliceView (0:Fin 40) x) q0 39 ownsA ownsB:=second
  have qBill : q0=16*N+1:=secondBill
  have qpos : 0<q0:=by
    rw [qBill]
    exact Nat.succ_pos _
  obtain ⟨cut,endEq⟩:=texEpochMeasuredBankAppend U V c0 p0 q0 13 0 39 ownsA ownsB first secondCut qpos
  let y:=run V (phaseSpliceView (0:Fin 40) x) q0
  have final : out=phaseSpliceNewCfg 14 y:=endEq
  have outA : out.tapeA=texActualRootAWritePrefixMaterial put d.tapeA ((-3:Int)*Int.ofNat N) (6*N+1):=
    (congrArg (fun q=>q.tapeA) final).trans yWritten
  have outB : out.tapeB=d.tapeB:=(congrArg (fun q=>q.tapeB) final).trans yHeldB
  have xDeep (z : Int) : texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp (d.tapeA z)=
      texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp (c.tapeA z):=(xFields p0 (Nat.le_refl _) z).1
  have xPerm (z : Int) : texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (d.tapeA z)=
      texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (c.tapeA z):=
    congrArg (texActualEpochPermanentReadMaterial EP) (xDeep z)
  refine ⟨cut,(congrArg (fun q=>q.headA) final).trans yA,(congrArg (fun q=>q.headB) final).trans (yB.trans dB),?_,?_,?_,?_,?_,?_⟩
  · intro z
    rw [outA]
    by_cases inside : (-3:Int)*Int.ofNat N≤z ∧ z<(-3:Int)*Int.ofNat N+Int.ofNat (6*N+1)
    · rw [texActualRootAWritePrefixMaterial,ite_eq_left inside]
      exact (texActualRootSelectedGuidePutFieldsMaterial ha0 hN hw ha hA hp EP EG (d.tapeA z) (fun _=>false)).1.trans (xPerm z)
    · rw [texActualRootAWritePrefixMaterial,ite_eq_right inside]
      exact xPerm z
  · intro z lo hi j
    rw [outA]
    have cast : Int.ofNat (6*N+1)=6*Int.ofNat N+1:=by
      rw [show Int.ofNat (6*N+1)=Int.ofNat (6*N)+Int.ofNat 1 from Int.natCast_add _ _,
        show Int.ofNat (6*N)=6*Int.ofNat N from Int.natCast_mul _ _]; rfl
    have inside : (-3:Int)*Int.ofNat N≤z ∧ z<(-3:Int)*Int.ofNat N+Int.ofNat (6*N+1):=⟨lo,by rw [cast]; omega⟩
    rw [texActualRootAWritePrefixMaterial,ite_eq_left inside]
    exact congrFun (texActualRootSelectedGuidePutFieldsMaterial ha0 hN hw ha hA hp EP EG (d.tapeA z) (fun _=>false)).2.1 j
  · intro z
    rw [outB]
    exact (xFields p0 (Nat.le_refl _) z).2
  · intro i hi
    rw [outB]
    exact xGuide i hi
  · intro i hi
    rw [outB]
    exact xMaster i hi
  · change p0+q0=29*N+3
    have pEq : p0=13*N+2:=firstBill
    have qEq : q0=16*N+1:=secondBill
    rw [pEq,qEq]
    omega

end TwoTapes.Physical.Preparation
