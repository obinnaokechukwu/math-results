module
public import WindowTexActualRootSelectedCloseLaneWriterCoreMaterial
public import WindowTexActualRootCloseLaneRunMaterial
public import WindowTexActualEpochRootRecordEndSetterMaterial
public import WindowUnaryEpochRootBArena
import Lean.Elab.Tactic.Omega
public import WindowTexActualRootClosingGuideSeekMaterial
public import WindowTexActualRootClosingBRewindMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualRootSelectedCloseLanePutFieldsMaterial {perm guides p b h k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (E : Fin p≃(Fin k→Fin g×Bool)) (lane : Fin k)
    (x : Fin (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)))
    (y : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)) :
    let out:=texActualRootSelectedCloseLanePutMaterial ha0 hN hw ha hA hp hd hh hr hg EP E lane x y
    (∀ j,texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP out j=
      if j=lane then texActualSharedUnitLaneMaterial hp hd hh hr (texEpochRecordGuidePos hg) E y lane
      else texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP x j) ∧
    texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG out=
      texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG x ∧
    texActualRootSelectedDeepAOtherMaterial ha0 hN hw ha hA hp out=
      texActualRootSelectedDeepAOtherMaterial ha0 hN hw ha hA hp x :=by
  intro out
  let old:=texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP x
  let value:=texActualSharedUnitLaneMaterial hp hd hh hr (texEpochRecordGuidePos hg) E y lane
  have f:=texActualRootSelectedPermanentPutFieldsMaterial ha0 hN hw ha hA hp EP EG x (fun j=>if j=lane then value else old j)
  exact ⟨fun j=>congrFun f.1 j,f.2.1,f.2.2⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual source-driven selected track copyback from the
returned entry-centered physical B record. Only that track's
permanent A interval is changed; other tracks, real independent
alignment guides, and all B cells are retained. -/
theorem texActualRootSelectedCloseLaneMeasuredMaterial {perm guides p b h k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (E : Fin p≃(Fin k→Fin g×Bool)) (lane : Fin k)
    (c : Configuration 3 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (N : Nat) (center : Int) (value : Int→Fin g×Bool) (entry : c.state=0)
    (minCenter : -Int.ofNat (N-1)≤center) (maxCenter : center≤Int.ofNat (N-1))
    (pose : c.headA=center-2*Int.ofNat N)
    (endChart : ∀ i≤4*N,texActualEpochRootRecordEndReadMaterial hd hh hr hg (c.tapeB (c.headB+Int.ofNat i))=(if i=4*N then (1:Fin 2) else 0))
    (columns : ∀ i≤4*N,texActualSharedUnitLaneMaterial hp hd hh hr (texEpochRecordGuidePos hg) E (c.tapeB (c.headB+Int.ofNat i)) lane=
      value (center-2*Int.ofNat N+Int.ofNat i))
    (ownsA ownsB writesA : Int→Prop)
    (grantA : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z∧writesA z)
    (grantB : ∀ i≤4*N,ownsB (c.headB+Int.ofNat i)) :
    let high:=fun w=>decide (texActualEpochRootRecordEndReadMaterial hd hh hr hg w=(1:Fin 2))
    let put:=texActualRootSelectedCloseLanePutMaterial ha0 hN hw ha hA hp hd hh hr hg EP E lane
    let T:=texActualRootCloseLaneTableMaterial high put
    let paid:=8*N+1
    let out:=run T c paid
    TexEpochMeasuredBankCut T c paid 2 ownsA ownsB ∧
    out.headA=center+2*Int.ofNat N ∧ out.headB=c.headB+Int.ofNat (4*N) ∧
    (∀ t≤paid,(run T c t).tapeB=c.tapeB) ∧
    (∀ i≤4*N,texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (out.tapeA (c.headA+Int.ofNat i)) lane=
      value (center-2*Int.ofNat N+Int.ofNat i)) ∧
    (∀ z,∀ j,j≠lane → texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (out.tapeA z) j=
      texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (c.tapeA z) j) ∧
    (∀ z,texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (out.tapeA z)=
      texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (c.tapeA z) ∧
      texActualRootSelectedDeepAOtherMaterial ha0 hN hw ha hA hp (out.tapeA z)=
      texActualRootSelectedDeepAOtherMaterial ha0 hN hw ha hA hp (c.tapeA z)) ∧
    (∀ z,z<c.headA ∨ c.headA+Int.ofNat (4*N)<z → out.tapeA z=c.tapeA z) :=by
  intro high put T paid out
  have highChart (i : Nat) (hi : i≤4*N) : high (c.tapeB (c.headB+Int.ofNat i))=decide (i=4*N):=by
    change decide (texActualEpochRootRecordEndReadMaterial hd hh hr hg (c.tapeB (c.headB+Int.ofNat i))=(1:Fin 2))=_
    rw [endChart i hi]
    by_cases last : i=4*N
    · rw [ite_eq_left last]
      exact (show decide ((1:Fin 2)=1)=true from rfl).trans (decide_eq_true_eq.mpr last).symm
    · rw [ite_eq_right last]
      exact (show decide ((0:Fin 2)=1)=false from rfl).trans (decide_eq_false_iff_not.mpr last).symm
  have inA (i : Nat) (hi : i≤4*N) : (-3:Int)*Int.ofNat N≤c.headA+Int.ofNat i ∧ c.headA+Int.ofNat i≤3*Int.ofNat N :=by
    rw [pose]
    exact epochStationarySourceColumn N i center minCenter maxCenter (by omega)
  obtain ⟨cut,atA,atB,copy,heldB⟩:=texActualRootCloseLaneRunMaterial high put c N entry highChart ownsA ownsB writesA
    (fun i hi=>grantA _ (inA i hi).1 (inA i hi).2) grantB
  have actualA : out.headA=center+2*Int.ofNat N:=by
    rw [atA,pose,show Int.ofNat (4*N)=4*Int.ofNat N from Int.natCast_mul _ _]
    omega
  have nextCast : Int.ofNat (4*N+1)=Int.ofNat (4*N)+1:=rfl
  have inside (z : Int) (hz : c.headA≤z ∧ z<c.headA+Int.ofNat (4*N+1)) :
      out.tapeA z=put (c.tapeA z) (c.tapeB (c.headB+(z-c.headA))):=by
    rw [copy]
    exact ite_eq_left hz
  have outside (z : Int) (hz : ¬(c.headA≤z ∧ z<c.headA+Int.ofNat (4*N+1))) :
      out.tapeA z=c.tapeA z:=by
    rw [copy]
    exact ite_eq_right hz
  refine ⟨cut,actualA,atB,heldB,?_,?_,?_,?_⟩
  · intro i hi
    let z:=c.headA+Int.ofNat i
    have nn : 0≤Int.ofNat i:=Int.natCast_nonneg i
    have cap : Int.ofNat i≤Int.ofNat (4*N):=Int.ofNat_le.mpr hi
    have hz : c.headA≤z ∧ z<c.headA+Int.ofNat (4*N+1):=by
      change c.headA≤c.headA+Int.ofNat i ∧ c.headA+Int.ofNat i<c.headA+Int.ofNat (4*N+1)
      rw [nextCast]
      constructor <;> omega
    have addr : c.headB+(z-c.headA)=c.headB+Int.ofNat i:=by dsimp only [z]; omega
    change texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (out.tapeA z) lane=value (center-2*Int.ofNat N+Int.ofNat i)
    rw [inside z hz,addr]
    have f:=texActualRootSelectedCloseLanePutFieldsMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E lane (c.tapeA z) (c.tapeB (c.headB+Int.ofNat i))
    exact ((f.1 lane).trans (ite_eq_left rfl)).trans (columns i hi)
  · intro z j ne
    by_cases hz : c.headA≤z ∧ z<c.headA+Int.ofNat (4*N+1)
    · rw [inside z hz]
      have f:=texActualRootSelectedCloseLanePutFieldsMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E lane (c.tapeA z) (c.tapeB (c.headB+(z-c.headA)))
      exact (f.1 j).trans (ite_eq_right ne)
    · rw [outside z hz]
  · intro z
    by_cases hz : c.headA≤z ∧ z<c.headA+Int.ofNat (4*N+1)
    · rw [inside z hz]
      exact (texActualRootSelectedCloseLanePutFieldsMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E lane (c.tapeA z) (c.tapeB (c.headB+(z-c.headA)))).2
    · rw [outside z hz]
      exact ⟨rfl,rfl⟩
  · intro z hz
    exact outside z (by rw [nextCast]; omega)

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual B-to-A copyback begins at the real retained
entry-alignment cue, not at a purported future head position.
The measured left seek attains precisely that source-left
coordinate and then the actual RecordEnd-driven copy runs. -/
theorem texActualRootSelectedCloseLaneSeekCopyMaterial {perm guides p b h k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (E : Fin p≃(Fin k→Fin g×Bool)) (lane : Fin k)
    (c : Configuration 2 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (N : Nat) (center : Int) (value : Int→Fin g×Bool) (entry : c.state=0)
    (minCenter : -Int.ofNat (N-1)≤center) (maxCenter : center≤Int.ofNat (N-1))
    (nonnegative : 0≤c.headA) (right : c.headA≤3*Int.ofNat N)
    (guideChart : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N →
      texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (c.tapeA z) lane=decide (z=center-2*Int.ofNat N))
    (endChart : ∀ i≤4*N,texActualEpochRootRecordEndReadMaterial hd hh hr hg (c.tapeB (c.headB+Int.ofNat i))=(if i=4*N then (1:Fin 2) else 0))
    (columns : ∀ i≤4*N,texActualSharedUnitLaneMaterial hp hd hh hr (texEpochRecordGuidePos hg) E (c.tapeB (c.headB+Int.ofNat i)) lane=
      value (center-2*Int.ofNat N+Int.ofNat i))
    (ownsA ownsB writesA : Int→Prop)
    (grantA : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z∧writesA z)
    (grantB : ∀ i≤4*N,ownsB (c.headB+Int.ofNat i)) :
    let mark:=fun w=>texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG w lane
    let high:=fun w=>decide (texActualEpochRootRecordEndReadMaterial hd hh hr hg w=(1:Fin 2))
    let put:=texActualRootSelectedCloseLanePutMaterial ha0 hN hw ha hA hp hd hh hr hg EP E lane
    let U:=signedRulerDriveTable (b:=TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b) mark .left .stay false
    let V:=texActualRootCloseLaneTableMaterial high put
    let T:=phaseSpliceTable U V 1 0
    let seed:=phaseSpliceOldCfg 3 c
    let p0:=(c.headA-(center-2*Int.ofNat N)).toNat+1
    let paid:=p0+(8*N+1)
    let out:=run T seed paid
    TexEpochMeasuredBankCut T seed paid 4 ownsA ownsB ∧
    out.headA=center+2*Int.ofNat N ∧ out.headB=c.headB+Int.ofNat (4*N) ∧ out.tapeB=c.tapeB ∧
    (∀ i≤4*N,texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (out.tapeA (center-2*Int.ofNat N+Int.ofNat i)) lane=
      value (center-2*Int.ofNat N+Int.ofNat i)) ∧
    (∀ z,∀ j,j≠lane → texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (out.tapeA z) j=
      texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (c.tapeA z) j) ∧
    (∀ z,texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (out.tapeA z)=
      texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (c.tapeA z) ∧
      texActualRootSelectedDeepAOtherMaterial ha0 hN hw ha hA hp (out.tapeA z)=
      texActualRootSelectedDeepAOtherMaterial ha0 hN hw ha hA hp (c.tapeA z)) ∧
    (∀ z,z<center-2*Int.ofNat N ∨ center-2*Int.ofNat N+Int.ofNat (4*N)<z → out.tapeA z=c.tapeA z) ∧
    paid≤14*N+2 :=by
  intro mark high put U V T seed p0 paid out
  have leN : Int.ofNat (N-1)≤Int.ofNat N:=Int.ofNat_le.mpr (Nat.sub_le N 1)
  have nn : 0≤Int.ofNat N:=Int.natCast_nonneg N
  have targetLo : (-3:Int)*Int.ofNat N≤center-2*Int.ofNat N:=by omega
  have before : center-2*Int.ofNat N≤c.headA:=by omega
  have park : ownsB c.headB:=by
    have h:=grantB 0 (Nat.zero_le _)
    change ownsB (c.headB+0) at h
    simpa only [Int.add_zero] using h
  obtain ⟨first,xA,xB,xTape,pbound⟩:=texActualRootClosingGuideSeekMaterial mark c entry N (center-2*Int.ofNat N)
    targetLo before right guideChart ownsA ownsB (fun z lo hi=>(grantA z lo hi).1) park
  let x:=run U c p0
  let d:=phaseSpliceView (0:Fin 3) x
  have dA : d.headA=center-2*Int.ofNat N:=xA
  have dB : d.headB=c.headB:=xB
  have dTapeA : d.tapeA=c.tapeA:=(xTape p0 (Nat.le_refl _)).1
  have dTapeB : d.tapeB=c.tapeB:=(xTape p0 (Nat.le_refl _)).2
  obtain ⟨second,yA,yB,yTapeB,yColumns,yOther,yGuides,yOutside⟩:=
    texActualRootSelectedCloseLaneMeasuredMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E lane d N center value rfl
      minCenter maxCenter dA
      (fun i hi=>by rw [dB,dTapeB]; exact endChart i hi)
      (fun i hi=>by rw [dB,dTapeB]; exact columns i hi) ownsA ownsB writesA grantA
      (fun i hi=>by rw [dB]; exact grantB i hi)
  obtain ⟨cut,last⟩:=texEpochMeasuredBankAppend U V c p0 (8*N+1) 1 0 2 ownsA ownsB first second (Nat.succ_pos _)
  let y:=run V d (8*N+1)
  have final : out=phaseSpliceNewCfg 2 y:=last
  have outA : out.tapeA=y.tapeA:=congrArg (fun q=>q.tapeA) final
  refine ⟨cut,(congrArg (fun q=>q.headA) final).trans yA,?_,
    (congrArg (fun q=>q.tapeB) final).trans ((yTapeB (8*N+1) (Nat.le_refl _)).trans dTapeB),?_,?_,?_,?_,?_⟩
  · have h : y.headB=d.headB+Int.ofNat (4*N):=yB
    exact (congrArg (fun q=>q.headB) final).trans (h.trans (congrArg (fun z=>z+Int.ofNat (4*N)) dB))
  · intro i hi
    rw [outA]
    have f:=yColumns i hi
    rw [dA] at f
    exact f
  · intro z j ne
    rw [outA]
    have f:=yOther z j ne
    rw [dTapeA] at f
    exact f
  · intro z
    rw [outA]
    have f:=yGuides z
    rw [dTapeA] at f
    exact f
  · intro z hz
    rw [outA]
    have f:=yOutside z (by rw [dA]; exact hz)
    rw [dTapeA] at f
    exact f
  · change p0+(8*N+1)≤14*N+2
    have h : p0≤6*N+1:=pbound
    omega

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Complete seven-mode actual closing lane: retained A guide
seek, real B-to-A permanent copyback, B-only rewind. A stays
at its attained positive right point, so the next track can
physically seek its own recorded beginning to the left. -/
theorem texActualRootSelectedCloseLaneCompleteMaterial {perm guides p b h k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (E : Fin p≃(Fin k→Fin g×Bool)) (lane : Fin k)
    (c : Configuration 2 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (N : Nat) (center : Int) (value : Int→Fin g×Bool) (entry : c.state=0)
    (minCenter : -Int.ofNat (N-1)≤center) (maxCenter : center≤Int.ofNat (N-1))
    (nonnegative : 0≤c.headA) (right : c.headA≤3*Int.ofNat N)
    (guideChart : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N →
      texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (c.tapeA z) lane=decide (z=center-2*Int.ofNat N))
    (endChart : ∀ i≤4*N,texActualEpochRootRecordEndReadMaterial hd hh hr hg (c.tapeB (c.headB+Int.ofNat i))=(if i=4*N then (1:Fin 2) else 0))
    (leftChart : ∀ i≤4*N,texEpochRecordLeftRead hg (c.tapeB (c.headB+Int.ofNat i))=decide (i=0))
    (columns : ∀ i≤4*N,texActualSharedUnitLaneMaterial hp hd hh hr (texEpochRecordGuidePos hg) E (c.tapeB (c.headB+Int.ofNat i)) lane=
      value (center-2*Int.ofNat N+Int.ofNat i))
    (ownsA ownsB writesA : Int→Prop)
    (grantA : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z∧writesA z)
    (grantB : ∀ i≤4*N,ownsB (c.headB+Int.ofNat i)) :
    let mark:=fun w=>texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG w lane
    let high:=fun w=>decide (texActualEpochRootRecordEndReadMaterial hd hh hr hg w=(1:Fin 2))
    let put:=texActualRootSelectedCloseLanePutMaterial ha0 hN hw ha hA hp hd hh hr hg EP E lane
    let U:=signedRulerDriveTable (b:=TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b) mark .left .stay false
    let V:=texActualRootCloseLaneTableMaterial high put
    let Q:=phaseSpliceTable U V 1 0
    let c0:=phaseSpliceOldCfg 3 c
    let W:=texActualRootClosingBRewindTableMaterial (a:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)) (b:=TexOriginalSharedFrameB p b) hg
    let T:=phaseSpliceTable Q W 4 0
    let seed:=phaseSpliceOldCfg 2 c0
    let p0:=(c.headA-(center-2*Int.ofNat N)).toNat+1
    let copyPaid:=p0+(8*N+1)
    let paid:=copyPaid+(4*N+1)
    let out:=run T seed paid
    TexEpochMeasuredBankCut T seed paid 6 ownsA ownsB ∧
    out.headA=center+2*Int.ofNat N ∧ out.headB=c.headB ∧ out.tapeB=c.tapeB ∧
    (∀ i≤4*N,texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (out.tapeA (center-2*Int.ofNat N+Int.ofNat i)) lane=
      value (center-2*Int.ofNat N+Int.ofNat i)) ∧
    (∀ z,∀ j,j≠lane → texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (out.tapeA z) j=
      texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (c.tapeA z) j) ∧
    (∀ z,texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (out.tapeA z)=
      texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (c.tapeA z) ∧
      texActualRootSelectedDeepAOtherMaterial ha0 hN hw ha hA hp (out.tapeA z)=
      texActualRootSelectedDeepAOtherMaterial ha0 hN hw ha hA hp (c.tapeA z)) ∧
    (∀ z,z<center-2*Int.ofNat N ∨ center-2*Int.ofNat N+Int.ofNat (4*N)<z → out.tapeA z=c.tapeA z) ∧
    paid≤18*N+3 :=by
  intro mark high put U V Q c0 W T seed p0 copyPaid paid out
  obtain ⟨first,xA,xB,xTapeB,xColumns,xOther,xGuides,xOutside,bound⟩:=
    texActualRootSelectedCloseLaneSeekCopyMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E lane c N center value entry
      minCenter maxCenter nonnegative right guideChart endChart columns ownsA ownsB writesA grantA grantB
  let x:=run Q c0 copyPaid
  let d:=phaseSpliceView (0:Fin 2) x
  have dA : d.headA=center+2*Int.ofNat N:=xA
  have dB : d.headB=c.headB+Int.ofNat (4*N):=xB
  have dTapeB : d.tapeB=c.tapeB:=xTapeB
  have addr (i : Nat) (hi : i≤4*N) : d.headB-Int.ofNat i=c.headB+Int.ofNat (4*N-i):=by
    have cast : Int.ofNat (4*N-i)=Int.ofNat (4*N)-Int.ofNat i:=Int.ofNat_sub hi
    rw [dB,cast]
    omega
  have backChart (i : Nat) (hi : i≤4*N) : texEpochRecordLeftRead hg (d.tapeB (d.headB-Int.ofNat i))=decide (i=4*N):=by
    rw [dTapeB,addr i hi]
    exact (leftChart (4*N-i) (by omega)).trans (decide_eq_decide.mpr (by omega))
  have park : ownsA d.headA:=(first.visited copyPaid (Nat.le_refl _)).1
  obtain ⟨second,yA,yB,held⟩:=texActualRootClosingBRewindMaterial hg d rfl N backChart ownsA ownsB park
    (fun i hi=>by rw [addr i hi]; exact grantB _ (by omega))
  obtain ⟨cut,last⟩:=texEpochMeasuredBankAppend Q W c0 copyPaid (4*N+1) 4 0 1 ownsA ownsB first second (Nat.succ_pos _)
  let y:=run W d (4*N+1)
  have final : out=phaseSpliceNewCfg 5 y:=last
  have outA : out.tapeA=x.tapeA:=(congrArg (fun q=>q.tapeA) final).trans (held (4*N+1) (Nat.le_refl _)).1
  have outB : out.tapeB=c.tapeB:=(congrArg (fun q=>q.tapeB) final).trans ((held (4*N+1) (Nat.le_refl _)).2.trans dTapeB)
  refine ⟨cut,(congrArg (fun q=>q.headA) final).trans (yA.trans dA),?_,outB,?_,?_,?_,?_,?_⟩
  · have h : y.headB=c.headB:=by rw [show y.headB=d.headB-Int.ofNat (4*N) from yB,dB]; omega
    exact (congrArg (fun q=>q.headB) final).trans h
  · intro i hi
    rw [outA]
    exact xColumns i hi
  · intro z j ne
    rw [outA]
    exact xOther z j ne
  · intro z
    rw [outA]
    exact xGuides z
  · intro z hz
    rw [outA]
    exact xOutside z hz
  · change copyPaid+(4*N+1)≤18*N+3
    have h : copyPaid≤14*N+2:=bound
    omega

end TwoTapes.Physical.Preparation
