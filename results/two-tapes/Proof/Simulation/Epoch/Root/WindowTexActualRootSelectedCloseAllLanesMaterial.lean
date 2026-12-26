module
public import WindowTexActualRootSelectedCloseFoldStepMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Every actual track is physically copied from the same returned
record exactly once, by the actual local banks. -/
theorem texActualRootSelectedCloseAllLanesMaterial {perm guides p b h k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (E : Fin p≃(Fin k→Fin g×Bool))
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
    (entry : seed.state=0) (aLo : 0≤seed.headA) (aHi : seed.headA≤3*Int.ofNat N) :
    let lanes:=List.finRange k
    let banks:=texActualRootSelectedCloseLaneBankMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E
    let F:=texActualRootCloseFoldBankMaterial banks lanes
    ∃ paid,paid≤k*(18*N+3) ∧
      TexEpochMeasuredBankCut F.table (F.enter seed) paid F.stop ownsA ownsB ∧
      let out:=run F.table (F.enter seed) paid
      0≤out.headA ∧ out.headA≤3*Int.ofNat N ∧ out.headB=seed.headB ∧ out.tapeB=seed.tapeB ∧
      (∀ z,texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (out.tapeA z)=
        texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (seed.tapeA z) ∧
        texActualRootSelectedDeepAOtherMaterial ha0 hN hw ha hA hp (out.tapeA z)=
        texActualRootSelectedDeepAOtherMaterial ha0 hN hw ha hA hp (seed.tapeA z)) ∧
      (∀ j,∀ i≤4*N,texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP
        (out.tapeA (center j-2*Int.ofNat N+Int.ofNat i)) j=value j (center j-2*Int.ofNat N+Int.ofNat i)) ∧
      (∀ j z,z<center j-2*Int.ofNat N ∨ center j-2*Int.ofNat N+Int.ofNat (4*N)<z →
        texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (out.tapeA z) j=
        texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (seed.tapeA z) j) :=by
  intro lanes banks F
  let readA:=texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP
  let readGuide:=texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG
  let otherA:=texActualRootSelectedDeepAOtherMaterial ha0 hN hw ha hA hp
  let I:=TexActualRootCloseFoldInvariantMaterial readA readGuide otherA N center value seed
  have initial : I [] seed:=by
    refine ⟨aLo,aHi,rfl,rfl,fun _=>rfl,fun _=>rfl,?_,?_⟩
    · intro j hj
      simp at hj
    · intro j z _
      rfl
  have origin : ownsA seed.headA ∧ ownsB seed.headB:=by
    refine ⟨(grantA _ (by omega) aHi).1,?_⟩
    have hb:=grantB 0 (Nat.zero_le _)
    simpa using hb
  have next (j : Fin k) (done : List (Fin k)) (d : Configuration 2 _ _) (_fresh : j∉done)
      (atEntry : d.state=0) (old : I done d) :
      ∃ paid,0<paid ∧ paid≤18*N+3 ∧
        TexEpochMeasuredBankCut (banks j) (phaseSpliceView (0:Fin 7) d) paid 6 ownsA ownsB ∧
        I (j::done) (phaseSpliceView (0:Fin 2) (run (banks j) (phaseSpliceView (0:Fin 7) d) paid)) :=
    texActualRootSelectedCloseFoldStepMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG E j seed d N center value
      minCenter maxCenter guideChart endChart leftChart columns ownsA ownsB writesA grantA grantB atEntry done old
  obtain ⟨paid,bound,cut,fields⟩:=
    texActualRootMeasuredCloseFoldMaterial banks I seed entry initial lanes (List.nodup_finRange k)
      (18*N+3) ownsA ownsB origin next
  have lengthEq : lanes.length=k:=List.length_finRange
  have timeBound : paid≤k*(18*N+3):=by simpa only [lengthEq] using bound
  let out:=run F.table (F.enter seed) paid
  let d:=phaseSpliceView (0:Fin 2) out
  have final : I lanes d:=fields
  refine ⟨paid,timeBound,cut,final.aLo,final.aHi,final.bHome,final.bHeld,?_,?_,?_⟩
  · intro z
    exact ⟨final.guideHeld z,final.otherHeld z⟩
  · intro j i hi
    exact final.copied j (List.mem_finRange j) i hi
  · intro j z outside
    exact final.untouched j z (Or.inr outside)

end TwoTapes.Physical.Preparation
