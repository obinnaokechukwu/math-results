module
public import WindowTexActualRootSelectedOriginMarkedFreshPrefixMaterial
public import WindowTexActualRootSelectedAllLanesMaterial
public import WindowTexActualRootLaneFoldLaunchMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Complete actual positive root synchronous loader before
its final independent RecordEnd author. It begins with the
protected master ruler, physically paints the fresh guides,
clears its bounded A guide corridor, and loads all actual
tracks in the same fixed table. The last lane ends at the
real right endpoint; no supplied future run or marking. -/
theorem texActualRootSelectedOriginMarkedPositiveLoadMaterial {perm guides base p h k g : Nat}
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
    (c : Configuration 2 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)))
    (N : Nat) (positive : 0<N) (entry : c.state=0) (origin : c.headA=0)
    (center : Fin k→Int) (symbol : Fin k→Int→Fin g)
    (minCenter : ∀ j,-Int.ofNat (N-1)≤center j) (maxCenter : ∀ j,center j≤Int.ofNat (N-1))
    (physical : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ∀ j,
      texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (c.tapeA z) j=(symbol j z,decide (z=center j)))
    (chart : ∀ i<N,let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (c.tapeB (c.headB+Int.ofNat i));
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=N))
    (ownsA ownsB writesA writesB : Int→Prop)
    (grantA : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z ∧ writesA z)
    (grantB : ∀ i≤4*N,ownsB (c.headB+Int.ofNat i) ∧ writesB (c.headB+Int.ofNat i)) :
    let U:=texActualRootSelectedOriginMarkedFreshPrefixTableMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EG D
    let low:=fun w=>rulerLowBit (unitRulerBits (texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg w))
    let high:=fun w=>rulerHighBit (unitRulerBits (texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg w))
    let lanes:=(List.finRange k).filter (fun j=>decide (j≠last))
    let banks:=texActualRootSelectedLaneNonfinalBankMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG D E low high
    let F:=texActualRootLaneFoldBankMaterial banks lanes
    let V:=texActualRootSelectedLaneFinalBankMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG D E low high last
    let L:=phaseSpliceTable F.table V F.stop 0
    let launch:=phaseSpliceOldMode 11 (texActualRootLaneFoldLaunchMaterial banks lanes)
    let T:=phaseSpliceTable U L 91 launch
    let c0:=phaseSpliceOldCfg 38 (phaseSpliceOldCfg 40 (phaseSpliceOldCfg 10 (phaseSpliceOldCfg 2 c)))
    let seed:=phaseSpliceOldCfg (F.count+11) c0
    let gr:=texEpochRecordGuidePos hg
    let read:=texActualSharedUnitLaneMaterial hp hd hh hr gr E
    ∃ paid,paid≤43*N+5+(k*(20*N+4)+(16*N+3)) ∧
      TexEpochMeasuredBankCut T seed paid (phaseSpliceNewMode 92 (phaseSpliceNewMode F.count 10)) ownsA ownsB ∧
      let out:=run T seed paid
      out.headA=center last+2*Int.ofNat N ∧ out.headB=c.headB+Int.ofNat (4*N) ∧
      (∀ z,texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (out.tapeA z)=
        texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (c.tapeA z)) ∧
      (∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ∀ j,
        texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (out.tapeA z) j=decide (z=center j-2*Int.ofNat N)) ∧
      (∀ z,(texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (out.tapeB z)).2=
        (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (c.tapeB z)).2) ∧
      (∀ i≤4*N,let z:=c.headB+Int.ofNat i;
        (∀ j,read (out.tapeB z) j=(symbol j (center j-2*Int.ofNat N+Int.ofNat i),decide (i=2*N))) ∧
        texEpochRecordLeftRead hg (out.tapeB z)=decide (i=0) ∧
        (∀ j : Fin (k+1),texEpochLaneGuideRead D hg (out.tapeB z) j=false)) ∧
      (∀ i<N,let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (out.tapeB (c.headB+Int.ofNat i));
        rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=N)) ∧
      (∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N →
        stationarySlotPayload (by decide : 0<2) (out.tapeA z)=(if z=0 then (1:Fin 2) else 0)) :=by
  intro U low high lanes banks F V L launch T c0 seed gr read
  obtain ⟨first,xA,xB,xPerm,xGuide,xRaw,xBGuide,xMaster,xOrigin,firstBill⟩:=
    texActualRootSelectedOriginMarkedFreshPrefixMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG D c N positive entry origin chart
      ownsA ownsB writesA writesB grantA grantB
  let p0:=(N+N)+(11*N+2)+(4*N+(6*N+1)+6*N)+((6*N+1)+4*N+(1+4*N))
  let x:=run U c0 p0
  let d:=phaseSpliceView (0:Fin 2) x
  have dA : d.headA=(-3:Int)*Int.ofNat N:=xA
  have dB : d.headB=c.headB:=xB
  have dPerm (z : Int) (lo : (-3:Int)*Int.ofNat N≤z) (hi : z≤3*Int.ofNat N) (j : Fin k) :
      texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (d.tapeA z) j=(symbol j z,decide (z=center j)):=
    (congrFun (xPerm z) j).trans (physical z lo hi j)
  have dRuler (i : Nat) (hi : i<N) : let w:=d.tapeB (d.headB+Int.ofNat i);
      low w=decide (i=0) ∧ high w=decide (i+1=N):=by
    rw [dB]
    exact xMaster i hi
  have observer (w v : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)))
      (held : (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr w).2=
        (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr v).2) : low w=low v ∧ high w=high v :=by
    have eq:=texActualRootEpochMasterBOfStationaryObserverMaterial h0 hc hb hp hB hd hh hr hg w v held
    exact ⟨congrArg (fun z=>rulerLowBit (unitRulerBits z)) eq,congrArg (fun z=>rulerHighBit (unitRulerBits z)) eq⟩
  have nonneg : 0≤Int.ofNat N:=Int.natCast_nonneg N
  have toLeft : d.headA≤-Int.ofNat N:=by rw [dA]; omega
  have highNow (i : Nat) (hi : i≤4*N) :
      texEpochLaneGuideRead D hg (d.tapeB (d.headB+Int.ofNat i)) (Fin.last k)=decide (i=4*N):=by
    rw [dB]
    exact (xBGuide i hi).2.1
  have leftNow (i : Nat) (hi : i≤4*N) :
      texEpochRecordLeftRead hg (d.tapeB (d.headB+Int.ofNat i))=decide (i=0):=by
    rw [dB]
    exact (xBGuide i hi).1
  obtain ⟨p1,bound1,second,yA,yB,yPerm,yGuide,yRaw,yColumns,_⟩:=
    texActualRootSelectedAllLanesMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG D E low high d N positive center symbol
      minCenter maxCenter dPerm dRuler (fun w v held=>observer w v held) ownsA ownsB writesA writesB grantA
      (fun i hi=>by rw [dB]; exact grantB i hi) rfl dA.ge toLeft highNow leftNow last xGuide
  have seedEq : phaseSpliceOldCfg 11 (F.enter d)=phaseSpliceView launch x:=by
    change phaseSpliceOldCfg 11 ((texActualRootLaneFoldBankMaterial banks lanes).enter (phaseSpliceView (0:Fin 2) x))=_
    exact congrArg (phaseSpliceOldCfg 11) (texActualRootLaneFoldLaunchViewMaterial banks lanes x)
  have second' : TexEpochMeasuredBankCut L (phaseSpliceOldCfg 11 (F.enter d)) p1 (phaseSpliceNewMode F.count 10) ownsA ownsB:=second
  have secondCut : TexEpochMeasuredBankCut L (phaseSpliceView launch x) p1 (phaseSpliceNewMode F.count 10) ownsA ownsB:=by
    rw [←seedEq]
    exact second'
  have p1pos : 0<p1:=by
    by_contra bad
    have eq : p1=0:=Nat.eq_zero_of_not_pos bad
    have hit:=secondCut.hit
    rw [eq] at hit
    change launch=phaseSpliceNewMode F.count 10 at hit
    have values:=congrArg Fin.val hit
    change (texActualRootLaneFoldLaunchMaterial banks lanes).val=F.count+10 at values
    rw [texActualRootLaneFoldLaunchValMaterial] at values
    omega
  obtain ⟨cut,endEq⟩:=texEpochMeasuredBankAppend U L c0 p0 p1 91 launch (phaseSpliceNewMode F.count 10)
    ownsA ownsB first secondCut p1pos
  let y:=run L (phaseSpliceOldCfg 11 (F.enter d)) p1
  let out:=run T seed (p0+p1)
  have final : out=phaseSpliceNewCfg 92 y:=by
    have h : out=phaseSpliceNewCfg 92 (run L (phaseSpliceView launch x) p1):=endEq
    rw [←seedEq] at h
    exact h
  have sameA : out.tapeA=y.tapeA:=congrArg (fun q=>q.tapeA) final
  have sameB : out.tapeB=y.tapeB:=congrArg (fun q=>q.tapeB) final
  have bRaw (z : Int) : (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (d.tapeB z)).2=
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (c.tapeB z)).2 :=by
    unfold texActualSharedUnitStationaryObserverMaterial
    rw [show stationarySlotOld gr (d.tapeB z)=stationarySlotOld gr (c.tapeB z) from xRaw z]
  have price0 : p0=43*N+5:=firstBill
  refine ⟨p0+p1, Nat.add_le_add (Nat.le_of_eq price0) bound1,cut,
    (congrArg (fun q=>q.headA) final).trans yA,?_,?_,?_,?_,?_,?_,?_⟩
  · change out.headB=c.headB+Int.ofNat (4*N)
    exact (congrArg (fun q=>q.headB) final).trans (yB.trans (congrArg (fun z=>z+Int.ofNat (4*N)) dB))
  · intro z
    rw [sameA]
    exact (yPerm z).1.trans (xPerm z)
  · intro z lo hi j
    rw [sameA]
    exact yGuide z lo hi j
  · intro z
    rw [sameB]
    exact (yRaw z).1.trans (bRaw z)
  · intro i hi
    rw [sameB]
    have f:=yColumns i hi
    rw [dB] at f
    refine ⟨f.1,f.2.1,?_⟩
    intro j
    by_cases same : j=Fin.last k
    · subst j
      exact f.2.2
    · have eq:=(yRaw (c.headB+Int.ofNat i)).2.2 j same
      exact eq.trans ((xBGuide i hi).2.2 j same)
  · intro i hi
    rw [sameB]
    let z:=c.headB+Int.ofNat i
    have same:=observer (y.tapeB z) (d.tapeB z) (yRaw z).1
    exact ⟨same.1.trans (xMaster i hi).1,same.2.trans (xMaster i hi).2⟩

  · intro z lo hi
    rw [sameA]
    have eq : stationarySlotPayload (by decide : 0<2) (y.tapeA z)=stationarySlotPayload (by decide : 0<2) (d.tapeA z):=
      congrArg Prod.fst (yPerm z).2
    exact eq.trans (xOrigin z lo hi)

end TwoTapes.Physical.Preparation
