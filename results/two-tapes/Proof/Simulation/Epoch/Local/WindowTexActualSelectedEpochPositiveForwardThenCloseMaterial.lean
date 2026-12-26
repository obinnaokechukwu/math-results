module
public import WindowTexActualRootHeaderForwardMaterial
public import WindowTexActualRootSelectedEpochPositiveCloseMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual two physical closing banks on one returned root
witness: traverse its actual positive header without writes and
close the literal master bank on the exact reached stationary
record. All true opening-derived charts are read from the
attained return tape, and transported through the literal
forward output before the measured copy. No global root
receipt or future physical output is assumed. -/
theorem texActualSelectedEpochPositiveForwardThenCloseMaterial {perm guides base p h k g : Nat}
    (ha0 : 0<TexActualEpochBaseAMaterial perm guides) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base))) (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (E : Fin p≃(Fin k→Fin g×Bool))
    (c : Configuration 2 (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw (UnitRulerB base))))
    (s N : Nat) (sPos : 0<s) (positive : 0<N) (tracks : 0<k) (entry : c.state=0) (aHome : c.headA=0)
    (center : Fin k→Int) (value : Fin k→Int→Fin g×Bool)
    (minCenter : ∀ j,-Int.ofNat (N-1)≤center j) (maxCenter : ∀ j,center j≤Int.ofNat (N-1))
    (header : ∀ i<s,let w:=c.tapeB (c.headB+Int.ofNat i);
      texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg) w=true ∧
      rulerHighBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) w)))=decide (i+1=s))
    (guideChart : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ∀ j,
      texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (c.tapeA z) j=decide (z=center j-2*Int.ofNat N))
    (endChart : ∀ i≤4*N,texActualEpochRootRecordEndReadMaterial hd hh hr hg (c.tapeB (c.headB+Int.ofNat s+Int.ofNat i))=(if i=4*N then (1:Fin 2) else 0))
    (leftChart : ∀ i≤4*N,texEpochRecordLeftRead hg (c.tapeB (c.headB+Int.ofNat s+Int.ofNat i))=decide (i=0))
    (columns : ∀ i≤4*N,∀ j,texActualSharedUnitLaneMaterial hp hd hh hr (texEpochRecordGuidePos hg) E (c.tapeB (c.headB+Int.ofNat s+Int.ofNat i)) j=
      value j (center j-2*Int.ofNat N+Int.ofNat i))
    (ownsA ownsB writesA : Int→Prop)
    (grantA : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z∧writesA z)
    (forwardLease : ∀ i≤s,ownsB (c.headB+Int.ofNat i))
    (grantB : ∀ i≤4*N,ownsB (c.headB+Int.ofNat s+Int.ofNat i))
    (ruler : ∀ i<N,let w:=texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg (c.tapeB (c.headB+Int.ofNat s+Int.ofNat i));
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=N)) :
    let A:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)
    let B:=TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw (UnitRulerB base))
    let F:=texActualRootHeaderForwardTableMaterial (a:=A) (texActualRootSelectedHeaderWriterMaterial hd hr hg)
    let forwardOut:=run F c s
    let closeSeed : Configuration 2 A B:=⟨0,forwardOut.tapeA,forwardOut.tapeB,forwardOut.headA,forwardOut.headB⟩
    let T:=texActualRootSelectedEpochPositiveCloseStaticMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG E
    TexEpochMeasuredBankCut F c s 1 ownsA ownsB ∧
    ∃ paid,paid≤14*N+2+k*(18*N+3)+(3*N+2) ∧
      TexEpochMeasuredBankCut T.table (phaseSpliceView T.entry closeSeed) paid T.stop ownsA ownsB ∧
      let out:=run T.table (phaseSpliceView T.entry closeSeed) paid
      out.headA=0 ∧ out.headB=c.headB+Int.ofNat s ∧ out.tapeB=c.tapeB ∧
      (∀ z,0≤z → z≤3*Int.ofNat N → stationarySlotPayload (by decide : 0<2) (out.tapeA z)=0) ∧
      (∀ z,texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (out.tapeA z)=
        texActualRootSelectedGuideReadMaterial ha0 hN hw ha hA hp EG (c.tapeA z)) ∧
      (∀ j,∀ i≤4*N,texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP
        (out.tapeA (center j-2*Int.ofNat N+Int.ofNat i)) j=value j (center j-2*Int.ofNat N+Int.ofNat i)) ∧
      (∀ j z,z<center j-2*Int.ofNat N ∨ center j-2*Int.ofNat N+Int.ofNat (4*N)<z →
        texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (out.tapeA z) j=
        texActualRootSelectedPermanentReadMaterial ha0 hN hw ha hA hp EP (c.tapeA z) j) :=by
  intro A B F forwardOut closeSeed T
  have park : ownsA c.headA :=by
    rw [aHome]
    have hN0 : (0:Int)≤Int.ofNat N:=Int.natCast_nonneg _
    exact (grantA 0 (mul_nonpos_of_nonpos_of_nonneg (by decide) hN0) (mul_nonneg (by decide) hN0)).1
  have fwd:=texActualRootHeaderForwardMaterial (texActualRootSelectedHeaderWriterMaterial hd hr hg) c entry s sPos header
    ownsA ownsB park forwardLease
  have fc : forwardOut=⟨1,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat s⟩ :=fwd.2.2
  have ca : closeSeed.tapeA=c.tapeA :=by
    change forwardOut.tapeA=c.tapeA
    rw [fc] -- exact retained A
  have cb : closeSeed.tapeB=c.tapeB :=by
    change forwardOut.tapeB=c.tapeB
    rw [fc] -- exact retained B
  have ha' : closeSeed.headA=0:=(congrArg Configuration.headA fc).trans aHome
  have hb' : closeSeed.headB=c.headB+Int.ofNat s:=congrArg Configuration.headB fc
  have close:=texActualRootSelectedEpochPositiveCloseMeasuredMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG E
    closeSeed N center value minCenter maxCenter
    (fun z lo hi j=>by rw [ca]; exact guideChart z lo hi j)
    (fun i hi=>by rw [cb,hb']; exact endChart i hi)
    (fun i hi=>by rw [cb,hb']; exact leftChart i hi)
    (fun i hi j=>by rw [cb,hb']; exact columns i hi j)
    ownsA ownsB writesA grantA (fun i hi=>by rw [hb']; exact grantB i hi)
    tracks rfl ha' positive (fun i hi=>by
      change _ ∧ _
      rw [cb,hb']
      exact ruler i hi)
  obtain ⟨paid,bound,cut,outA,outB,heldB,tags,heldGuide,copy,outside⟩:=close
  refine ⟨fwd.1,paid,bound,cut,outA,outB.trans hb',heldB.trans cb,tags,?_,copy,?_⟩
  · intro z
    rw [←ca]
    exact heldGuide z
  · intro j z hz
    rw [←ca]
    exact outside j z hz

end TwoTapes.Physical.Preparation
