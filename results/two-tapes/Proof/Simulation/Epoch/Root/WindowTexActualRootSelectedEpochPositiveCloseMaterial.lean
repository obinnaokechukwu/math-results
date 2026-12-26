module
public import WindowTexActualRootSelectedClosingCopyMaterial
public import WindowTexActualRootSelectedEpochPositiveCloseBankMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Real positive root close after the actual header-forward
return to D0. No supplied execution: each paid row comes from
the fixed physical banks, the actual returned B columns and
the initial stationary A alignment guide. -/
theorem texActualRootSelectedEpochPositiveCloseMaterial {perm guides p b h k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (E : Fin p≃(Fin k→Fin g×Bool))
    (low high : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)→Bool)
    (seed : Configuration 2 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (N : Nat) (center : Fin k → Int) (value : Fin k → Int → Fin g×Bool)
    (minCenter : ∀ j,-Int.ofNat (N-1)≤center j) (maxCenter : ∀ j,center j≤Int.ofNat (N-1))
    (guideChart : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ∀ j,
      texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (seed.tapeA z) j=decide (z=center j-2*Int.ofNat N))
    (endChart : ∀ i≤4*N,texActualEpochRootRecordEndReadMaterial hd hh hr hg (seed.tapeB (seed.headB+Int.ofNat i))=(if i=4*N then (1:Fin 2) else 0))
    (leftChart : ∀ i≤4*N,texEpochRecordLeftRead hg (seed.tapeB (seed.headB+Int.ofNat i))=decide (i=0))
    (columns : ∀ i≤4*N,∀ j,texActualSharedUnitLaneMaterial hp hd hh hr (texEpochRecordGuidePos hg) E (seed.tapeB (seed.headB+Int.ofNat i)) j=
      value j (center j-2*Int.ofNat N+Int.ofNat i))
    (ownsA ownsB writesA : Int→Prop)
    (grantA : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z∧writesA z)
    (grantB : ∀ i≤4*N,ownsB (seed.headB+Int.ofNat i))
    (tracks : 0<k) (entry : seed.state=0) (aHome : seed.headA=0) (positive : 0<N)
    (ruler : ∀ i<N,let w:=seed.tapeB (seed.headB+Int.ofNat i); low w=decide (i=0) ∧ high w=decide (i+1=N)) :
    let T:=texActualRootSelectedEpochPositiveCloseBankMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E low high
    ∃ paid,paid≤14*N+2+k*(18*N+3)+(3*N+2) ∧
      TexEpochMeasuredBankCut T.table (T.enter seed) paid T.stop ownsA ownsB ∧
      let out:=run T.table (T.enter seed) paid
      out.headA=0 ∧ out.headB=seed.headB ∧ out.tapeB=seed.tapeB ∧
      (∀ z,0≤z → z≤3*Int.ofNat N → stationarySlotPayload (by decide : 0<2) (out.tapeA z)=0) ∧
      (∀ z,texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (out.tapeA z)=
        texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (seed.tapeA z)) ∧
      (∀ j,∀ i≤4*N,texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP
        (out.tapeA (center j-2*Int.ofNat N+Int.ofNat i)) j=value j (center j-2*Int.ofNat N+Int.ofNat i)) ∧
      (∀ j z,z<center j-2*Int.ofNat N ∨ center j-2*Int.ofNat N+Int.ofNat (4*N)<z →
        texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (out.tapeA z) j=
        texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (seed.tapeA z) j) :=by
  intro T
  let G:=texActualRootSelectedClosingCopyBankMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E low high
  obtain ⟨p0,bound,first,xLo,xHi,xB,xTapeB,xTag,xGuide,xCols,xOutside⟩:=
    texActualRootSelectedClosingCopyMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E low high seed N center value
      minCenter maxCenter guideChart endChart leftChart columns ownsA ownsB writesA grantA grantB tracks entry aHome positive ruler
  let x:=run G.table (G.enter seed) p0
  let d:=phaseSpliceView (0:Fin 2) x
  have dB : d.headB=seed.headB:=xB
  have dTapeB : d.tapeB=seed.tapeB:=xTapeB
  have park : ownsB d.headB:=by rw [dB]; simpa using grantB 0 (Nat.zero_le _)
  have originWrite : writesA 0:=by
    have nonneg : 0≤Int.ofNat N:=Int.natCast_nonneg N
    exact (grantA _ (by omega) (by omega)).2
  let V:=texActualRootScratchOriginHomeConsumeTableMaterial (a:=TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
    (b:=TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)
  obtain ⟨second,yA,yB,yTapeB,yRaw,yTag,homeBound⟩:=
    texActualRootScratchOriginHomeConsumeMaterial d rfl N xLo xHi xTag ownsA ownsB writesA
      (fun z lo hi=>by
        have nonneg : 0≤Int.ofNat N:=Int.natCast_nonneg N
        exact (grantA z (by omega) hi).1) park originWrite
  let q0:=d.headA.toNat+1+1
  have cut2 : TexEpochMeasuredBankCut V (phaseSpliceView (0:Fin 4) x) q0 3 ownsA ownsB:=by
    change TexEpochMeasuredBankCut V (phaseSpliceOldCfg 2 d) q0 3 ownsA ownsB at second
    have eq : phaseSpliceOldCfg 2 d=phaseSpliceView (0:Fin 4) x:=rfl
    rwa [eq] at second
  have qpos : 0<q0:=by dsimp [q0]; omega
  obtain ⟨cut,last⟩:=texEpochMeasuredBankAppend G.table V (G.enter seed) p0 q0 G.stop 0 3 ownsA ownsB first cut2 qpos
  let y:=run V (phaseSpliceView (0:Fin 4) x) q0
  let out:=run T.table (T.enter seed) (p0+q0)
  have final : out=phaseSpliceNewCfg G.count y:=last
  have rawRead (z : Int) : texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (y.tapeA z)=
      texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (d.tapeA z):=by
    unfold texActualRootSelectedPermanentReadMaterial texActualRootSelectedDeepAReadMaterial
    exact congrArg (fun w=>texActualEpochPermanentReadMaterial EP (texSelectedStartupDeepA ha0 hN hw ha hA hp w)) (yRaw z)
  have guideRead (z : Int) : texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (y.tapeA z)=
      texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (d.tapeA z):=by
    unfold texActualRootSelectedGuideReadMaterial texActualRootSelectedDeepAReadMaterial
    exact congrArg (fun w=>texActualEpochGuideReadMaterial EG (texSelectedStartupDeepA ha0 hN hw ha hA hp w)) (yRaw z)
  have sameA : out.tapeA=y.tapeA:=congrArg (fun q=>q.tapeA) final
  refine ⟨p0+q0,Nat.add_le_add bound homeBound,cut,
    (congrArg (fun q=>q.headA) final).trans yA,(congrArg (fun q=>q.headB) final).trans (yB.trans dB),
    (congrArg (fun q=>q.tapeB) final).trans (yTapeB.trans dTapeB),?_,?_,?_,?_⟩
  · intro z lo hi
    change stationarySlotPayload (by decide : 0<2) (out.tapeA z)=0
    rw [sameA]
    exact yTag z lo hi
  · intro z
    change texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (out.tapeA z)=_
    rw [sameA]
    exact (guideRead z).trans (xGuide z)
  · intro j i hi
    change texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (out.tapeA (center j-2*Int.ofNat N+Int.ofNat i)) j=_
    rw [sameA]
    exact (congrFun (rawRead _) j).trans (xCols j i hi)
  · intro j z outside
    change texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (out.tapeA z) j=_
    rw [sameA]
    exact (congrFun (rawRead z) j).trans (xOutside j z outside)

end TwoTapes.Physical.Preparation
