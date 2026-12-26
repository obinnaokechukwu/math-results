module
public import WindowTexActualEpochUnitRootOpenRawTwelveMaterial
public import WindowTexActualEpochUnitRootProductOriginMarkMaterial
public import WindowTexActualEpochUnitRootMasterColumnMaterial
public import WindowTexActualEpochRootProductOrdinaryInputMaterial
public import WindowTexActualEpochMeasuredBankAppend
public import WindowTexActualEpochRootRecordEndSetterMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The current chosen fixed twelve-mode root opening, on the same
selected A/B carrier as recursion. It implements the paper's cold
unit input without any old raw carrier identity: decode ordinary
input into the permanent tuple, physically mark the origin and its
one-cell short gate, then the literal five synchronous record
writes and actual return. The first existing paid write also
authors both singleton master endpoints at D0=Bparent on the
true deepest selected B plane. No extra tick or stale guide. The root's later fixed epoch dispatch
is a distinct bank; neither command service nor full epoch is
asserted here. -/
def texActualEpochUnitRootOpenMasterProductTwelveTableMaterial {perm guides base p h k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)) (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hbase : 0<base) (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base))) (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (D : (Fin (k+1) → Bool)≃Fin h) (EP : Fin perm≃(Fin k → Fin g×Bool))
    (E : Fin p≃(Fin k → Fin g×Bool)) :
    Table 12 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)) (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)) :=
  texActualEpochUnitRootOpenRawTwelveTableMaterial
    (texActualEpochUnitRootProductOriginMarkPutMaterial ha0 hN hw ha hA hp EP)
    (texActualEpochUnitRootMasterColumnPutMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg D (texActualEpochPermanentReadMaterial EP) E)

/-- The actual ordinary input embedding and the real fixed twelve
mode bank provide the exact cold root stationary chart, true
physical end-bit chart, root unit high gate and zero header,
and both genuine deepest master ruler endpoints at D0.
The initialization is eleven paid ticks, with all visited heads
owned and the original outside input unread and physically held. -/
theorem texActualEpochUnitRootOpenMasterProductTwelveMeasuredMaterial {perm guides base p h k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)) (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hbase : 0<base) (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base))) (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (D : (Fin (k+1) → Bool)≃Fin h) (EP : Fin perm≃(Fin k → Fin g×Bool)) (EG : Fin guides≃(Fin k → Bool))
    (E : Fin p≃(Fin k → Fin g×Bool))
    (coldA : Fin (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))) (coldB : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)))
    (blank : Fin g) (ordinary : Int → Fin g) (Bparent : Int)
    (ownsA ownsB writesA writesB : Int → Prop)
    (leaseA : ∀ z,(-2:Int)≤z → z≤2 → ownsA z)
    (leaseB : ∀ i≤4,ownsB (Bparent+Int.ofNat i)∧writesB (Bparent+Int.ofNat i))
    (writeMark : writesA 0) :
    let gr:=texEpochRecordGuidePos hg
    let A:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)
    let B:=TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)
    let c : Configuration 12 A B:=
      ⟨0,(fun z=>texActualEpochRootProductOrdinaryInputWordMaterial ha0 hN hw ha hA hp EP EG coldA blank (ordinary z)),
        (fun _=>coldB),0,Bparent⟩
    let T:=texActualEpochUnitRootOpenMasterProductTwelveTableMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg D EP E
    let R:=run T c
    let out:=R 11
    let logical : TexActualVirtualRecordMaterial k g:=⟨fun j z=>if j.val=0 then ordinary z else blank,fun _=>0⟩
    let readA:=texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP
    let guideA:=texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG
    let readB:=texActualSharedUnitLaneMaterial hp hd hh hr gr E
    let endRead:=texActualEpochRootRecordEndReadMaterial hd hh hr hg
    let master:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg
    let high:=fun w : Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    TexEpochMeasuredBankCut T c 11 (11:Fin 12) ownsA ownsB ∧ out.headA=0 ∧ out.headB=Bparent ∧
    (∀ z j,readA (out.tapeA z) j=(logical.data j z,decide (z=0))) ∧
    (∀ z j,guideA (out.tapeA z) j=false) ∧
    (∀ i<5,∀ j,readB (out.tapeB (Bparent+Int.ofNat i)) j=
      (logical.data j ((-2:Int)+Int.ofNat i),decide (i=2))) ∧
    (∀ i<5,endRead (out.tapeB (Bparent+Int.ofNat i))=(if i=4 then (1:Fin 2) else 0)) ∧
    (∀ i<5,texEpochRecordLeftRead hg (out.tapeB (Bparent+Int.ofNat i))=decide (i=0)) ∧
    (∀ i<5,∀ j,texEpochLaneGuideRead D hg (out.tapeB (Bparent+Int.ofNat i)) j=false) ∧
    texActualSharedUnitTokenMaterial hr gr (out.tapeB Bparent)=false ∧ high (out.tapeA 0)=true ∧
    (rulerLowBit (unitRulerBits (master (out.tapeB Bparent)))=true ∧
      rulerHighBit (unitRulerBits (master (out.tapeB Bparent)))=true) ∧
    (∀ z,z≠0 → out.tapeA z=c.tapeA z) ∧
    (∀ z,z<Bparent ∨ Bparent+4<z → out.tapeB z=c.tapeB z) ∧
    (∀ z,¬writesA z → out.tapeA z=c.tapeA z) ∧
    ∀ z,¬writesB z → out.tapeB z=c.tapeB z := by
  intro gr A B c T R out logical readA guideA readB endRead master high
  let mark:=texActualEpochUnitRootProductOriginMarkPutMaterial ha0 hN hw ha hA hp EP
  let put:=texActualEpochUnitRootMasterColumnPutMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg D (texActualEpochPermanentReadMaterial EP) E
  let markedA:=overwrite c.tapeA 0 (mark (c.tapeA 0))
  obtain ⟨visits,done,homeA,homeB,tapeA,words,awayA,awayB,heldA,heldB⟩:=
    texActualEpochUnitRootOpenRawTwelveMeasuredMaterial mark put c rfl ownsA ownsB writesA writesB leaseA leaseB writeMark
  have tapeAEq : out.tapeA=markedA :=tapeA
  have rootMark:=texActualEpochUnitRootProductOriginMarkFieldsMaterial ha0 hN hw ha hA hp EP EG (c.tapeA 0)
  have readInitial (z : Int) (j : Fin k) :
      readA (c.tapeA z) j=(logical.data j z,false) :=
    (texActualEpochRootProductOrdinaryInputFieldsMaterial ha0 hN hw ha hA hp EP EG coldA blank (ordinary z)).1 j
  have guideInitial (z : Int) (j : Fin k) : guideA (c.tapeA z) j=false :=
    (texActualEpochRootProductOrdinaryInputFieldsMaterial ha0 hN hw ha hA hp EP EG coldA blank (ordinary z)).2 j
  have markChart (z : Int) (j : Fin k) :
      readA (markedA z) j=(logical.data j z,decide (z=0)) := by
    by_cases atOrigin:z=0
    · subst z
      change readA (overwrite c.tapeA 0 (mark (c.tapeA 0)) 0) j=_
      rw [overwrite,ite_eq_left rfl]
      exact (rootMark.1 j).trans (congrArg (fun v : Fin g×Bool=>(v.1,true)) (readInitial 0 j))
    · change readA (overwrite c.tapeA 0 (mark (c.tapeA 0)) z) j=_
      rw [overwrite,ite_eq_right atOrigin,readInitial z j]
      simp [atOrigin]
  have guideChart (z : Int) (j : Fin k) : guideA (markedA z) j=false :=by
    by_cases atOrigin:z=0
    · subst z
      change guideA (overwrite c.tapeA 0 (mark (c.tapeA 0)) 0) j=false
      rw [overwrite,ite_eq_left rfl]
      exact (congrFun rootMark.2.1 j).trans (guideInitial 0 j)
    · change guideA (overwrite c.tapeA 0 (mark (c.tapeA 0)) z) j=false
      rw [overwrite,ite_eq_right atOrigin]
      exact guideInitial z j
  have rootHigh : high (out.tapeA 0)=true :=by
    rw [tapeAEq]
    change high (overwrite c.tapeA 0 (mark (c.tapeA 0)) 0)=true
    rw [overwrite,ite_eq_left rfl]
    exact rootMark.2.2.2
  have allWritten (i : Nat) (hi : i<5) :
      let z:=Bparent+Int.ofNat i
      let ap:=(-2:Int)+Int.ofNat i
      (∀ j,readB (out.tapeB z) j=readA (markedA ap) j) ∧
      endRead (out.tapeB z)=(if i=4 then (1:Fin 2) else 0) ∧
      texEpochRecordLeftRead hg (out.tapeB z)=decide (i=0) ∧
      (∀ j,texEpochLaneGuideRead D hg (out.tapeB z) j=false) ∧
      texActualSharedUnitTokenMaterial hr gr (out.tapeB z)=false ∧
      (i=0 → rulerLowBit (unitRulerBits (master (out.tapeB z)))=true ∧
        rulerHighBit (unitRulerBits (master (out.tapeB z)))=true) :=by
    intro z ap
    have actual : out.tapeB z=put (markedA ap) (c.tapeB z) (decide (i=0)) (if i=4 then (1:Fin 2) else 0) :=words i hi
    rw [actual]
    obtain ⟨cols,tag,left,guides,zero,masterAtStart⟩:=
      texActualEpochUnitRootMasterColumnFieldsMaterial ha0 hN hw ha hA hp hbase h0 hc hb hB hd hh hr hg D (texActualEpochPermanentReadMaterial EP) E
        (markedA ap) (c.tapeB z) (decide (i=0)) (if i=4 then (1:Fin 2) else 0)
    refine ⟨cols,tag,left,guides,zero,?_⟩
    intro start
    exact masterAtStart (by simp [start])
  have first : ∀ t<11,(R t).state≠11 :=by
    intro t ht eq
    have stateVal : (R t).state.val=t :=(visits t ht.le).1
    have bad : (R t).state.val=11 :=congrArg Fin.val eq
    exact (Nat.ne_of_lt ht) (stateVal.symm.trans bad)
  refine ⟨⟨first,done,fun t ht=>(visits t ht).2⟩,homeA,homeB,?_,?_,?_,?_,?_,?_,?_,rootHigh,?_,awayA,awayB,heldA,heldB⟩
  · intro z j
    rw [tapeAEq]
    exact markChart z j
  · intro z j
    rw [tapeAEq]
    exact guideChart z j
  · intro i hi j
    have lane:=(allWritten i hi).1 j
    have chartHit:=(markChart ((-2:Int)+Int.ofNat i) j)
    rw [lane,chartHit]
    have addressEq : ((-2:Int)+Int.ofNat i=0) ↔ i=2 :=by
      simp only [Int.ofNat_eq_natCast]
      omega
    exact congrArg (fun b : Bool=>(logical.data j ((-2:Int)+Int.ofNat i),b)) (decide_eq_decide.mpr addressEq)
  · intro i hi
    exact (allWritten i hi).2.1
  · intro i hi
    exact (allWritten i hi).2.2.1
  · intro i hi j
    exact (allWritten i hi).2.2.2.1 j
  · have z:=(allWritten 0 (by decide)).2.2.2.2.1
    change texActualSharedUnitTokenMaterial hr gr (out.tapeB (Bparent+Int.ofNat 0))=false at z
    simpa using z
  · have bits:=(allWritten 0 (by decide)).2.2.2.2.2 rfl
    change rulerLowBit (unitRulerBits (master (out.tapeB (Bparent+Int.ofNat 0))))=true ∧
      rulerHighBit (unitRulerBits (master (out.tapeB (Bparent+Int.ofNat 0))))=true at bits
    simpa using bits

end TwoTapes.Physical.Preparation
