module
public import WindowTexActualRootSelectedPermanentGuideCarrierMaterial
public import WindowTexActualRootSelectedLaneLoadMeasuredMaterial
public import WindowUnaryEpochRootBArena
public import WindowTexActualRootSelectedAlignmentStampMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualRootLaneSeekMeterMaterial
public import WindowTexActualRootStationaryPairedRewindMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- On the once chosen permanent×guide A, the actual lane
source decoder is the corresponding permanent field, not the
newly recorded alignment marker. The measured synchronous
copy therefore loads the actual original symbols and exactly
one logical mark at its center. The true selected starting
coordinate is established by the separate marker/meter rows. -/
theorem texActualRootSelectedLaneLoadFromPermanentMaterial {perm guides p b h k g : Nat}
    (h0 : 0<TexActualEpochBaseAMaterial perm guides)
    (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool))
    (lane : Fin k) (consume : Bool)
    (c : Configuration 3 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (N : Nat) (center : Int) (symbol : Int→Fin g) (entry : c.state=0)
    (minCenter : -Int.ofNat (N-1)≤center) (maxCenter : center≤Int.ofNat (N-1))
    (pose : c.headA=center-2*Int.ofNat N)
    (physical : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N →
      texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hp EP (c.tapeA z) lane=(symbol z,decide (z=center)))
    (highChart : ∀ i≤4*N,texEpochLaneGuideRead D hg (c.tapeB (c.headB+Int.ofNat i)) (Fin.last k)=decide (i=4*N))
    (leftChart : ∀ i≤4*N,texEpochRecordLeftRead hg (c.tapeB (c.headB+Int.ofNat i))=decide (i=0))
    (ownsA ownsB writesB : Int→Prop)
    (grantA : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z)
    (grantB : ∀ i≤4*N,ownsB (c.headB+Int.ofNat i) ∧ writesB (c.headB+Int.ofNat i)) :
    let readA:=fun w=>texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hp EP w lane
    let gr:=texEpochRecordGuidePos hg
    let read:=texActualSharedUnitLaneMaterial hp hd hh hr gr E
    let T:=texActualRootSelectedLaneLoadTableMaterial hp hd hh hr hg D E lane consume readA
    let R:=run T c
    let paid:=8*N+1
    let out:=R paid
    TexEpochMeasuredBankCut T c paid 2 ownsA ownsB ∧
    out.headA=center+2*Int.ofNat N ∧ out.headB=c.headB+Int.ofNat (4*N) ∧
    (∀ t≤paid,(R t).tapeA=c.tapeA) ∧
    (∀ t≤paid,∀ z,texEpochRecordLeftRead hg ((R t).tapeB z)=texEpochRecordLeftRead hg (c.tapeB z) ∧
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr ((R t).tapeB z)).2=
        (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (c.tapeB z)).2 ∧
      (∀ j : Fin (k+1),j≠Fin.last k → texEpochLaneGuideRead D hg ((R t).tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j)) ∧
    (∀ i≤4*N,let z:=c.headB+Int.ofNat i;
      read (out.tapeB z) lane=(symbol (center-2*Int.ofNat N+Int.ofNat i),decide (i=2*N)) ∧
      (∀ j,j≠lane → read (out.tapeB z) j=read (c.tapeB z) j) ∧
      texEpochRecordLeftRead hg (out.tapeB z)=decide (i=0) ∧
      texEpochLaneGuideRead D hg (out.tapeB z) (Fin.last k)=(if consume then false else decide (i=4*N))) ∧
    (∀ z,z<c.headB ∨ c.headB+Int.ofNat (4*N)<z → out.tapeB z=c.tapeB z) :=by
  intro readA gr read T R paid out
  have inA (i : Nat) (hi : i≤4*N) :
      (-3:Int)*Int.ofNat N≤c.headA+Int.ofNat i ∧ c.headA+Int.ofNat i≤3*Int.ofNat N :=by
    rw [pose]
    exact epochStationarySourceColumn N i center minCenter maxCenter (by omega)
  obtain ⟨cut,atA,atB,aHeld,held,columns,exterior⟩:=
    texActualRootSelectedLaneLoadMeasuredMaterial hp hd hh hr hg D E lane consume readA c N entry
      highChart leftChart ownsA ownsB writesB (fun i hi=>grantA _ (inA i hi).1 (inA i hi).2) grantB
  have far : out.headA=center+2*Int.ofNat N:=by
    change out.headA=c.headA+Int.ofNat (4*N) at atA
    rw [atA,pose,show Int.ofNat (4*N)=4*Int.ofNat N from Int.natCast_mul _ _]
    omega
  refine ⟨cut,far,atB,aHeld,held,?_,exterior⟩
  intro i hi
  let z:=c.headB+Int.ofNat i
  have data (j : Fin k):read (out.tapeB z) j=if j=lane then readA (c.tapeA (c.headA+Int.ofNat i)) else read (c.tapeB z) j:=(columns i hi).1 j
  have src :=physical (c.headA+Int.ofNat i) (inA i hi).1 (inA i hi).2
  have markEq : (c.headA+Int.ofNat i=center)↔i=2*N :=by
    have cast : Int.ofNat (2*N)=2*Int.ofNat N:=Int.natCast_mul _ _
    constructor
    · intro h
      apply Int.ofNat.inj
      rw [cast]
      rw [pose] at h
      omega
    · intro h
      rw [h,pose,cast]
      omega
  have chosen : read (out.tapeB z) lane=readA (c.tapeA (c.headA+Int.ofNat i)) :=
    (data lane).trans (ite_eq_left rfl)
  have value : readA (c.tapeA (c.headA+Int.ofNat i))=(symbol (center-2*Int.ofNat N+Int.ofNat i),decide (i=2*N)) :=by
    change texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hp EP (c.tapeA (c.headA+Int.ofNat i)) lane=_
    rw [src]
    refine Prod.ext ?_ (decide_eq_decide.mpr markEq)
    rw [pose]
  exact ⟨chosen.trans value,fun j ne=>(data j).trans (ite_eq_right ne),(columns i hi).2.1,(columns i hi).2.2⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Real selected alignment author followed by the synchronous
load of that same track. The original permanent field is not
changed, and the independent guide fact is the paid stamp,
not an inferred alignment from the logical virtual mark. -/
theorem texActualRootSelectedLaneStampLoadMaterial {perm guides p b h k g : Nat}
    (h0 : 0<TexActualEpochBaseAMaterial perm guides)
    (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool)) (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool))
    (lane : Fin k) (consume : Bool)
    (c : Configuration 2 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (N : Nat) (center : Int) (symbol : Int→Fin g) (entry : c.state=0)
    (minCenter : -Int.ofNat (N-1)≤center) (maxCenter : center≤Int.ofNat (N-1))
    (pose : c.headA=center-2*Int.ofNat N)
    (physical : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N →
      texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hp EP (c.tapeA z) lane=(symbol z,decide (z=center)))
    (highChart : ∀ i≤4*N,texEpochLaneGuideRead D hg (c.tapeB (c.headB+Int.ofNat i)) (Fin.last k)=decide (i=4*N))
    (leftChart : ∀ i≤4*N,texEpochRecordLeftRead hg (c.tapeB (c.headB+Int.ofNat i))=decide (i=0))
    (ownsA ownsB writesA writesB : Int→Prop)
    (writeAtSource : writesA c.headA)
    (grantA : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z)
    (grantB : ∀ i≤4*N,ownsB (c.headB+Int.ofNat i) ∧ writesB (c.headB+Int.ofNat i)) :
    let readA:=fun w=>texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hp EP w lane
    let gr:=texEpochRecordGuidePos hg
    let read:=texActualSharedUnitLaneMaterial hp hd hh hr gr E
    let U:=texActualRootSelectedAlignmentStampTableMaterial h0 hN hw ha hA hp (b:=TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b) EG lane
    let V:=texActualRootSelectedLaneLoadTableMaterial hp hd hh hr hg D E lane consume readA
    let T:=phaseSpliceTable U V 1 0
    let seed:=phaseSpliceOldCfg 3 c
    let R:=run T seed
    let paid:=1+(8*N+1)
    let out:=R paid
    TexEpochMeasuredBankCut T seed paid 4 ownsA ownsB ∧
    out.headA=center+2*Int.ofNat N ∧ out.headB=c.headB+Int.ofNat (4*N) ∧
    (∀ z,texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hp EP (out.tapeA z)=
      texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hp EP (c.tapeA z) ∧
      texActualRootSelectedDeepAOtherMaterial h0 hN hw ha hA hp (out.tapeA z)=
        texActualRootSelectedDeepAOtherMaterial h0 hN hw ha hA hp (c.tapeA z) ∧
      ∀ j : Fin k,texActualRootSelectedGuideReadMaterial h0 hN hw ha hA hp EG (out.tapeA z) j=
        if z=c.headA ∧ j=lane then true else texActualRootSelectedGuideReadMaterial h0 hN hw ha hA hp EG (c.tapeA z) j) ∧
    (∀ z,texEpochRecordLeftRead hg (out.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z) ∧
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (out.tapeB z)).2=
        (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (c.tapeB z)).2 ∧
      (∀ j : Fin (k+1),j≠Fin.last k → texEpochLaneGuideRead D hg (out.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j)) ∧
    (∀ i≤4*N,let z:=c.headB+Int.ofNat i;
      read (out.tapeB z) lane=(symbol (center-2*Int.ofNat N+Int.ofNat i),decide (i=2*N)) ∧
      (∀ j,j≠lane → read (out.tapeB z) j=read (c.tapeB z) j) ∧
      texEpochRecordLeftRead hg (out.tapeB z)=decide (i=0) ∧
      texEpochLaneGuideRead D hg (out.tapeB z) (Fin.last k)=(if consume then false else decide (i=4*N))) ∧
    (∀ z,z<c.headB ∨ c.headB+Int.ofNat (4*N)<z → out.tapeB z=c.tapeB z) :=by
  intro readA gr read U V T seed R paid out
  let x:=run U c 1
  let d:=phaseSpliceView (0:Fin 3) x
  let S:=run V d
  obtain ⟨rangeLo,rangeHi⟩:=epochStationarySourceColumn N 0 center minCenter maxCenter (by omega)
  have sourceOwn : ownsA c.headA:=by
    rw [pose]
    apply grantA
    · simpa using rangeLo
    · simpa using rangeHi
  have bOwn : ownsB c.headB:=by
    have h:=(grantB 0 (by omega)).1
    change ownsB (c.headB+0) at h
    simpa only [Int.add_zero] using h
  obtain ⟨first,xA,xB,xHeld,xMark,xFields,xOutside,_⟩:=
    texActualRootSelectedAlignmentStampMaterial h0 hN hw ha hA hp EP EG lane c entry ownsA ownsB writesA sourceOwn bOwn writeAtSource
  have dA : d.headA=c.headA:=xA
  have dB : d.headB=c.headB:=xB
  have dHeld : d.tapeB=c.tapeB:=xHeld
  have physicalD (z : Int) (lo : (-3:Int)*Int.ofNat N≤z) (hi : z≤3*Int.ofNat N) :
    texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hp EP (d.tapeA z) lane=(symbol z,decide (z=center)) :=by
    have eq:=congrFun (xFields z).1 lane
    exact eq.trans (physical z lo hi)
  obtain ⟨second,yA,yB,yAHeld,yBHeld,yColumns,yOutside⟩:=
    texActualRootSelectedLaneLoadFromPermanentMaterial h0 hN hw ha hA hp hd hh hr hg EP D E lane consume d N center symbol rfl
      minCenter maxCenter (dA.trans pose) physicalD
      (fun i hi=>by rw [dB,dHeld]; exact highChart i hi) (fun i hi=>by rw [dB,dHeld]; exact leftChart i hi)
      ownsA ownsB writesB grantA (fun i hi=>by rw [dB]; exact grantB i hi)
  obtain ⟨cut,last⟩:=texEpochMeasuredBankAppend U V c 1 (8*N+1) 1 0 2 ownsA ownsB first second (by omega)
  have final : out=phaseSpliceNewCfg 2 (S (8*N+1)):=last
  have aOut : out.tapeA=x.tapeA:=(congrArg (fun q=>q.tapeA) final).trans (yAHeld (8*N+1) (Nat.le_refl _))
  have bOut : out.tapeB=(S (8*N+1)).tapeB:=congrArg (fun q=>q.tapeB) final
  have finalA : out.headA=center+2*Int.ofNat N:=(congrArg (fun q=>q.headA) final).trans yA
  have finalB : out.headB=c.headB+Int.ofNat (4*N):=by
    rw [final]
    change (S (8*N+1)).headB=_
    rw [yB,dB]
  refine ⟨cut,finalA,finalB,?_,?_,?_,?_⟩
  · intro z
    rw [aOut]
    refine ⟨(xFields z).1,(xFields z).2.1,?_⟩
    intro j
    by_cases loc : z=c.headA
    · subst z
      by_cases same : j=lane
      · subst j
        rw [ite_eq_left (show c.headA=c.headA ∧ lane=lane from ⟨rfl,rfl⟩)]
        exact xMark
      · have no : ¬(c.headA=c.headA ∧ j=lane):=fun h=>same h.2
        rw [ite_eq_right no]
        exact (xFields c.headA).2.2 j same
    · have no : ¬(z=c.headA ∧ j=lane):=fun h=>loc h.1
      rw [ite_eq_right no,xOutside z loc]
  · intro z
    rw [bOut]
    have h:=yBHeld (8*N+1) (Nat.le_refl _) z
    rw [dHeld] at h
    exact h
  · intro i hi
    rw [bOut]
    have h:=yColumns i hi
    rw [dB,dHeld] at h
    exact h
  · intro z hz
    rw [bOut]
    have h:=yOutside z (by rw [dB]; exact hz)
    rw [dHeld] at h
    exact h

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Eleven fixed actual states per physical selected lane.
The permanent mark seek and master radius attain the very
configuration at which the real alignment and data load
are launched. The paid clock and tape custody refer to
that one installed finite table. -/
theorem texActualRootSelectedLaneSeekStampLoadMaterial {perm guides p b h k g : Nat}
    (h0 : 0<TexActualEpochBaseAMaterial perm guides)
    (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool)) (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool))
    (lane : Fin k) (consume : Bool)
    (c : Configuration 2 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (N : Nat) (center : Int) (symbol : Int→Fin g) (entry : c.state=0)
    (minCenter : -Int.ofNat (N-1)≤center) (maxCenter : center≤Int.ofNat (N-1))
    (positive : 0<N)
    (startLo : (-3:Int)*Int.ofNat N≤c.headA) (startBefore : c.headA≤center)
    (low high : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b) → Bool)
    (ruler : ∀ i<N,let w:=c.tapeB (c.headB+Int.ofNat i); low w=decide (i=0) ∧ high w=decide (i+1=N))
    (physical : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N →
      texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hp EP (c.tapeA z) lane=(symbol z,decide (z=center)))
    (highChart : ∀ i≤4*N,texEpochLaneGuideRead D hg (c.tapeB (c.headB+Int.ofNat i)) (Fin.last k)=decide (i=4*N))
    (leftChart : ∀ i≤4*N,texEpochRecordLeftRead hg (c.tapeB (c.headB+Int.ofNat i))=decide (i=0))
    (ownsA ownsB writesA writesB : Int→Prop)
    (writeAtSource : writesA (center-2*Int.ofNat N))
    (grantA : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z)
    (grantB : ∀ i≤4*N,ownsB (c.headB+Int.ofNat i) ∧ writesB (c.headB+Int.ofNat i)) :
    let readA:=fun w=>texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hp EP w lane
    let gr:=texEpochRecordGuidePos hg
    let read:=texActualSharedUnitLaneMaterial hp hd hh hr gr E
    let U:=texActualRootSelectedAlignmentStampTableMaterial h0 hN hw ha hA hp (b:=TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b) EG lane
    let V:=texActualRootSelectedLaneLoadTableMaterial hp hd hh hr hg D E lane consume readA
    let W:=phaseSpliceTable U V 1 0
    let Q:=texActualRootLaneSeekMeterTableMaterial (fun w=>(readA w).2) low high
    let T:=phaseSpliceTable Q W 5 0
    let c0:=phaseSpliceOldCfg 4 c
    let seed:=phaseSpliceOldCfg 5 c0
    let R:=run T seed
    let seekPaid:=(center-c.headA).toNat+1+(N+N)
    let paid:=seekPaid+(1+(8*N+1))
    let out:=R paid
    TexEpochMeasuredBankCut T seed paid 10 ownsA ownsB ∧
    out.headA=center+2*Int.ofNat N ∧ out.headB=c.headB+Int.ofNat (4*N) ∧
    (∀ z,texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hp EP (out.tapeA z)=
      texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hp EP (c.tapeA z) ∧
      texActualRootSelectedDeepAOtherMaterial h0 hN hw ha hA hp (out.tapeA z)=
        texActualRootSelectedDeepAOtherMaterial h0 hN hw ha hA hp (c.tapeA z) ∧
      ∀ j : Fin k,texActualRootSelectedGuideReadMaterial h0 hN hw ha hA hp EG (out.tapeA z) j=
        if z=center-2*Int.ofNat N ∧ j=lane then true else texActualRootSelectedGuideReadMaterial h0 hN hw ha hA hp EG (c.tapeA z) j) ∧
    (∀ z,texEpochRecordLeftRead hg (out.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z) ∧
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (out.tapeB z)).2=
        (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (c.tapeB z)).2 ∧
      (∀ j : Fin (k+1),j≠Fin.last k → texEpochLaneGuideRead D hg (out.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j)) ∧
    (∀ i≤4*N,let z:=c.headB+Int.ofNat i;
      read (out.tapeB z) lane=(symbol (center-2*Int.ofNat N+Int.ofNat i),decide (i=2*N)) ∧
      (∀ j,j≠lane → read (out.tapeB z) j=read (c.tapeB z) j) ∧
      texEpochRecordLeftRead hg (out.tapeB z)=decide (i=0) ∧
      texEpochLaneGuideRead D hg (out.tapeB z) (Fin.last k)=(if consume then false else decide (i=4*N))) ∧
    (∀ z,z<c.headB ∨ c.headB+Int.ofNat (4*N)<z → out.tapeB z=c.tapeB z) ∧ paid≤16*N+3 :=by
  intro readA gr read U V W Q T c0 seed R seekPaid paid out
  obtain ⟨first,xA,xB,xTapeA,xTapeB,seekBound⟩:=
    texActualRootLaneSeekMeterMaterial (fun w=>(readA w).2) low high c entry N positive center minCenter maxCenter startLo startBefore
      (fun z lo hi=>congrArg Prod.snd (physical z lo hi)) ruler ownsA ownsB grantA (fun i hi=>(grantB i (by omega)).1)
  let x:=run Q c0 seekPaid
  let d:=phaseSpliceView (0:Fin 2) x
  have dA : d.headA=center-2*Int.ofNat N:=xA
  have dB : d.headB=c.headB:=xB
  have dTapeA : d.tapeA=c.tapeA:=xTapeA
  have dTapeB : d.tapeB=c.tapeB:=xTapeB
  obtain ⟨second,yA,yB,yAF,yBF,yCols,yExt⟩:=
    texActualRootSelectedLaneStampLoadMaterial h0 hN hw ha hA hp hd hh hr hg EP EG D E lane consume d N center symbol rfl
      minCenter maxCenter dA (fun z lo hi=>by rw [dTapeA]; exact physical z lo hi)
      (fun i hi=>by rw [dTapeB,dB]; exact highChart i hi) (fun i hi=>by rw [dTapeB,dB]; exact leftChart i hi)
      ownsA ownsB writesA writesB (by rw [dA]; exact writeAtSource) grantA (fun i hi=>by rw [dB]; exact grantB i hi)
  have localCut : TexEpochMeasuredBankCut W (phaseSpliceView (0:Fin 5) x) (1+(8*N+1)) 4 ownsA ownsB:=second
  obtain ⟨cut,last⟩:=texEpochMeasuredBankAppend Q W c0 seekPaid (1+(8*N+1)) 5 0 4 ownsA ownsB first localCut (by omega)
  let y:=run W (phaseSpliceOldCfg 3 d) (1+(8*N+1))
  have final : out=phaseSpliceNewCfg 6 y:=last
  have aOut : out.tapeA=y.tapeA:=congrArg (fun q=>q.tapeA) final
  have bOut : out.tapeB=y.tapeB:=congrArg (fun q=>q.tapeB) final
  have atA : out.headA=center+2*Int.ofNat N:=(congrArg (fun q=>q.headA) final).trans yA
  have atB : out.headB=c.headB+Int.ofNat (4*N):=by
    rw [final]
    change y.headB=_
    rw [show y.headB=d.headB+Int.ofNat (4*N) from yB,dB]
  refine ⟨cut,atA,atB,?_,?_,?_,?_,?_⟩
  · intro z
    rw [aOut]
    have f:=yAF z
    rw [dTapeA,dA] at f
    exact f
  · intro z
    rw [bOut]
    have f:=yBF z
    rw [dTapeB] at f
    exact f
  · intro i hi
    rw [bOut]
    have f:=yCols i hi
    rw [dB,dTapeB] at f
    exact f
  · intro z hz
    rw [bOut]
    have f:=yExt z (by rw [dB]; exact hz)
    rw [dTapeB] at f
    exact f
  · change seekPaid+(1+(8*N+1))≤16*N+3
    have h : seekPaid≤8*N+1:=seekBound
    omega

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The complete genuine nonfinal physical lane bank, with
the paired read-only rewind following the real loading
terminal. The temporary high remains, so the next lane can
be measured on the same record. -/
theorem texActualRootSelectedLaneNonfinalMaterial {perm guides p b h k g : Nat}
    (h0 : 0<TexActualEpochBaseAMaterial perm guides)
    (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool)) (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool))
    (lane : Fin k)
    (c : Configuration 2 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (N : Nat) (center : Int) (symbol : Int→Fin g) (entry : c.state=0)
    (minCenter : -Int.ofNat (N-1)≤center) (maxCenter : center≤Int.ofNat (N-1))
    (positive : 0<N)
    (startLo : (-3:Int)*Int.ofNat N≤c.headA) (startBefore : c.headA≤center)
    (low high : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b) → Bool)
    (ruler : ∀ i<N,let w:=c.tapeB (c.headB+Int.ofNat i); low w=decide (i=0) ∧ high w=decide (i+1=N))
    (physical : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N →
      texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hp EP (c.tapeA z) lane=(symbol z,decide (z=center)))
    (highChart : ∀ i≤4*N,texEpochLaneGuideRead D hg (c.tapeB (c.headB+Int.ofNat i)) (Fin.last k)=decide (i=4*N))
    (leftChart : ∀ i≤4*N,texEpochRecordLeftRead hg (c.tapeB (c.headB+Int.ofNat i))=decide (i=0))
    (ownsA ownsB writesA writesB : Int→Prop)
    (writeAtSource : writesA (center-2*Int.ofNat N))
    (grantA : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z)
    (grantB : ∀ i≤4*N,ownsB (c.headB+Int.ofNat i) ∧ writesB (c.headB+Int.ofNat i)) :
    let readA:=fun w=>texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hp EP w lane
    let gr:=texEpochRecordGuidePos hg
    let read:=texActualSharedUnitLaneMaterial hp hd hh hr gr E
    let U:=texActualRootSelectedAlignmentStampTableMaterial h0 hN hw ha hA hp (b:=TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b) EG lane
    let V:=texActualRootSelectedLaneLoadTableMaterial hp hd hh hr hg D E lane false readA
    let W:=phaseSpliceTable U V 1 0
    let Q:=texActualRootLaneSeekMeterTableMaterial (fun w=>(readA w).2) low high
    let L:=phaseSpliceTable Q W 5 0
    let c0:=phaseSpliceOldCfg 4 c
    let c1:=phaseSpliceOldCfg 5 c0
    let Vrew:=texActualRootStationaryPairedRewindTableMaterial (a:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)) (b:=TexOriginalSharedFrameB p b) hg
    let T:=phaseSpliceTable L Vrew 10 0
    let seed:=phaseSpliceOldCfg 2 c1
    let R:=run T seed
    let seekPaid:=(center-c.headA).toNat+1+(N+N)
    let loadPaid:=seekPaid+(1+(8*N+1))
    let paid:=loadPaid+(4*N+1)
    let out:=R paid
    TexEpochMeasuredBankCut T seed paid 12 ownsA ownsB ∧
    out.headA=center-2*Int.ofNat N ∧ out.headB=c.headB ∧
    (∀ z,texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hp EP (out.tapeA z)=
      texActualRootSelectedPermanentReadMaterial h0 hN hw ha hA hp EP (c.tapeA z) ∧
      texActualRootSelectedDeepAOtherMaterial h0 hN hw ha hA hp (out.tapeA z)=
        texActualRootSelectedDeepAOtherMaterial h0 hN hw ha hA hp (c.tapeA z) ∧
      ∀ j : Fin k,texActualRootSelectedGuideReadMaterial h0 hN hw ha hA hp EG (out.tapeA z) j=
        if z=center-2*Int.ofNat N ∧ j=lane then true else texActualRootSelectedGuideReadMaterial h0 hN hw ha hA hp EG (c.tapeA z) j) ∧
    (∀ z,texEpochRecordLeftRead hg (out.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z) ∧
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (out.tapeB z)).2=
        (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (c.tapeB z)).2 ∧
      (∀ j : Fin (k+1),j≠Fin.last k → texEpochLaneGuideRead D hg (out.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j)) ∧
    (∀ i≤4*N,let z:=c.headB+Int.ofNat i;
      read (out.tapeB z) lane=(symbol (center-2*Int.ofNat N+Int.ofNat i),decide (i=2*N)) ∧
      (∀ j,j≠lane → read (out.tapeB z) j=read (c.tapeB z) j) ∧
      texEpochRecordLeftRead hg (out.tapeB z)=decide (i=0) ∧
      texEpochLaneGuideRead D hg (out.tapeB z) (Fin.last k)=decide (i=4*N)) ∧
    (∀ z,z<c.headB ∨ c.headB+Int.ofNat (4*N)<z → out.tapeB z=c.tapeB z) ∧ paid≤20*N+4 :=by
  intro readA gr read U V W Q L c0 c1 Vrew T seed R seekPaid loadPaid paid out
  obtain ⟨first,xA,xB,xAF,xBF,xCols,xExt,xBound⟩:=
    texActualRootSelectedLaneSeekStampLoadMaterial h0 hN hw ha hA hp hd hh hr hg EP EG D E lane false c N center symbol entry
      minCenter maxCenter positive startLo startBefore low high ruler physical highChart leftChart
      ownsA ownsB writesA writesB writeAtSource grantA grantB
  let x:=run L c1 loadPaid
  let d:=phaseSpliceView (0:Fin 2) x
  have dA : d.headA=center+2*Int.ofNat N:=xA
  have dB : d.headB=c.headB+Int.ofNat (4*N):=xB
  have baddr (i : Nat) (hi : i≤4*N) : d.headB-Int.ofNat i=c.headB+Int.ofNat (4*N-i):=by
    have cast : Int.ofNat (4*N-i)=Int.ofNat (4*N)-Int.ofNat i:=Int.ofNat_sub hi
    rw [dB,cast]
    omega
  have backward : ∀ i≤4*N,texEpochRecordLeftRead hg (d.tapeB (d.headB-Int.ofNat i))=decide (i=4*N) :=by
    intro i hi
    rw [baddr i hi]
    have f:=(xCols (4*N-i) (by omega)).2.2.1
    have test : (4*N-i=0)↔(i=4*N):=by omega
    exact f.trans (decide_eq_decide.mpr test)
  have aGrant (i : Nat) (hi : i≤4*N) : ownsA (d.headA-Int.ofNat i):=by
    have eq : d.headA-Int.ofNat i=center-2*Int.ofNat N+Int.ofNat (4*N-i):=by
      have cast : Int.ofNat (4*N-i)=Int.ofNat (4*N)-Int.ofNat i:=Int.ofNat_sub hi
      rw [dA,cast,show Int.ofNat (4*N)=4*Int.ofNat N from Int.natCast_mul _ _]
      omega
    rw [eq]
    have f:=epochStationarySourceColumn N (4*N-i) center minCenter maxCenter (by omega)
    exact grantA _ f.1 f.2
  have bGrant (i : Nat) (hi : i≤4*N) : ownsB (d.headB-Int.ofNat i):=by
    rw [baddr i hi]
    exact (grantB _ (by omega)).1
  obtain ⟨second,yA,yB,held⟩:=texActualRootStationaryPairedRewindMaterial hg d rfl N backward ownsA ownsB aGrant bGrant
  have pos : 0<4*N+1:=Nat.succ_pos _
  obtain ⟨cut,last⟩:=texEpochMeasuredBankAppend L Vrew c1 loadPaid (4*N+1) 10 0 1 ownsA ownsB first second pos
  let y:=run Vrew d (4*N+1)
  have final : out=phaseSpliceNewCfg 11 y:=last
  have sameA : out.tapeA=x.tapeA:=(congrArg (fun q=>q.tapeA) final).trans (held (4*N+1) (Nat.le_refl _)).1
  have sameB : out.tapeB=x.tapeB:=(congrArg (fun q=>q.tapeB) final).trans (held (4*N+1) (Nat.le_refl _)).2
  refine ⟨cut,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [final]
    change y.headA=_
    rw [yA,dA,show Int.ofNat (4*N)=4*Int.ofNat N from Int.natCast_mul _ _]
    omega
  · rw [final]
    change y.headB=_
    rw [yB,dB]
    omega
  · intro z
    rw [sameA]
    exact xAF z
  · intro z
    rw [sameB]
    exact xBF z
  · intro i hi
    rw [sameB]
    exact xCols i hi
  · intro z hz
    rw [sameB]
    exact xExt z hz
  · change loadPaid+(4*N+1)≤20*N+4
    have h : loadPaid≤16*N+3:=xBound
    omega

end TwoTapes.Physical.Preparation
