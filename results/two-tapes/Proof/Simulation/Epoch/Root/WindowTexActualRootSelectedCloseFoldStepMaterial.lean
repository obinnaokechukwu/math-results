module
public import WindowTexActualRootSelectedCloseLaneCompleteMaterial
public import WindowTexActualRootCloseFoldInvariantMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal seven-mode lane selected from the fixed finite
track index. No numeric cell count is part of a table row. -/
def texActualRootSelectedCloseLaneBankMaterial {perm guides p b h k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (E : Fin p≃(Fin k→Fin g×Bool)) (lane : Fin k)
    : Table 7 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b) :=
  let mark:=fun w=>texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG w lane
  let high:=fun w=>decide (texActualEpochRootRecordEndReadMaterial hd hh hr hg w=(1:Fin 2))
  let put:=texActualRootSelectedCloseLanePutMaterial ha0 hN hw ha hA hp hd hh hr hg EP E lane
  let U:=signedRulerDriveTable (b:=TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b) mark .left .stay false
  let V:=texActualRootCloseLaneTableMaterial high put
  let Q:=phaseSpliceTable U V 1 0
  let W:=texActualRootClosingBRewindTableMaterial (a:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)) (b:=TexOriginalSharedFrameB p b) hg
  phaseSpliceTable Q W 4 0

/-- One actually attained closing lane suffices for the
finite-list induction. The actual B record and all recorded
A alignment guides survive each lane. -/
theorem texActualRootSelectedCloseFoldStepMaterial {perm guides p b h k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (E : Fin p≃(Fin k→Fin g×Bool)) (lane : Fin k)
    (seed d : Configuration 2 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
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
    (entry : d.state=0) (done : List (Fin k))
    (old : TexActualRootCloseFoldInvariantMaterial
      (texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP)
      (texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG)
      (texActualRootSelectedDeepAOtherMaterial ha0 hN hw ha hA hp)
      N center value seed done d) :
    let T:=texActualRootSelectedCloseLaneBankMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E lane
    ∃ paid,0<paid ∧ paid≤18*N+3 ∧
      TexEpochMeasuredBankCut T (phaseSpliceView (0:Fin 7) d) paid 6 ownsA ownsB ∧
      TexActualRootCloseFoldInvariantMaterial
        (texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP)
        (texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG)
        (texActualRootSelectedDeepAOtherMaterial ha0 hN hw ha hA hp)
        N center value seed (lane::done) (phaseSpliceView (0:Fin 2) (run T (phaseSpliceView (0:Fin 7) d) paid)) :=by
  intro T
  have guideNow (z : Int) (lo : (-3:Int)*Int.ofNat N≤z) (hi : z≤3*Int.ofNat N) :
      texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (d.tapeA z) lane=decide (z=center lane-2*Int.ofNat N):=
    (congrFun (old.guideHeld z) lane).trans (guideChart z lo hi lane)
  obtain ⟨cut,yA,yB,yTapeB,yCols,yOthers,yGuides,yOutside,bound⟩:=
    texActualRootSelectedCloseLaneCompleteMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E lane d N (center lane) (value lane) entry
      (minCenter lane) (maxCenter lane) old.aLo old.aHi guideNow
      (fun i hi=>by rw [old.bHeld,old.bHome]; exact endChart i hi)
      (fun i hi=>by rw [old.bHeld,old.bHome]; exact leftChart i hi)
      (fun i hi=>by rw [old.bHeld,old.bHome]; exact columns i hi lane)
      ownsA ownsB writesA grantA (fun i hi=>by rw [old.bHome]; exact grantB i hi)
  let paid:=(d.headA-(center lane-2*Int.ofNat N)).toNat+1+(8*N+1)+(4*N+1)
  let y:=phaseSpliceView (0:Fin 2) (run T (phaseSpliceView (0:Fin 7) d) paid)
  have seedEq : phaseSpliceView (0:Fin 7) d=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 3 d):=by
    cases d
    simp_all [phaseSpliceView,phaseSpliceOldCfg,phaseSpliceOldMode]
  have localCut : TexEpochMeasuredBankCut T (phaseSpliceView (0:Fin 7) d) paid 6 ownsA ownsB:=by
    rw [seedEq]
    exact cut
  have outA : y.headA=center lane+2*Int.ofNat N:=by
    dsimp only [y]
    rw [seedEq]
    exact yA
  have nNonnegative : 0≤Int.ofNat N:=Int.natCast_nonneg N
  have lo : 0≤y.headA:=by
    rw [outA]
    have h:=minCenter lane
    have le : Int.ofNat (N-1)≤Int.ofNat N:=Int.ofNat_le.mpr (Nat.sub_le N 1)
    omega
  have hi : y.headA≤3*Int.ofNat N:=by
    rw [outA]
    have h:=maxCenter lane
    have le : Int.ofNat (N-1)≤Int.ofNat N:=Int.ofNat_le.mpr (Nat.sub_le N 1)
    omega
  refine ⟨paid,by dsimp [paid]; omega,bound,localCut,?_⟩
  apply texActualRootCloseFoldInvariantAdvanceMaterial _ _ _ N center value seed d y done lane lo hi
  · dsimp only [y]
    rw [seedEq]
    exact yB
  · dsimp only [y]
    rw [seedEq]
    exact yTapeB
  · intro z
    dsimp only [y]
    rw [seedEq]
    exact (yGuides z).1
  · intro z
    dsimp only [y]
    rw [seedEq]
    exact (yGuides z).2
  · intro i hi
    dsimp only [y]
    rw [seedEq]
    exact yCols i hi
  · intro z j ne
    dsimp only [y]
    rw [seedEq]
    exact yOthers z j ne
  · intro z h
    dsimp only [y]
    rw [seedEq]
    exact yOutside z h
  · exact old

end TwoTapes.Physical.Preparation
