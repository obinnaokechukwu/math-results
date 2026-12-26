module
public import WindowTexActualDetectorAllFitTable
public import WindowTexOriginalActualFitPrefixFailedCore
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual causal physical prefix chart for the sticky finite
test. Previous lanes' actual saved glyph/valid prefix is still
staged on their selected A field, all W data and original raw B
remain unchanged and no shift occurs before all have passed. -/
structure TexActualDetectorFitPrefixChart {p hRaw b k r g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (Aj W : Int) (m : Nat) (used head : Fin k→Nat)
    (base : Configuration 90 ((2*TexOriginalDirectDonorA p hRaw)) (TexEpochRecordGuideSize r*TexActualDetectorRawB p b))
    (done : Nat) (x : Configuration 90 ((2*TexOriginalDirectDonorA p hRaw)) (TexEpochRecordGuideSize r*TexActualDetectorRawB p b)) : Prop where
  mode : x.state=texOriginalActualFitStickyLaunch (texOriginalActualFitPrefixFailed m used head done)
  a : x.headA=Aj
  b : x.headB=W+Int.ofNat (6*m)
  keepA : ∀ z,texEpochIncomingSlotProtected hp (x.tapeA z)=texEpochIncomingSlotProtected hp (base.tapeA z)
  rawB : ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (base.tapeB z)
  leftB : ∀ z,texEpochRecordLeftRead hg (x.tapeB z)=texEpochRecordLeftRead hg (base.tapeB z)
  wallB : ∀ z,texEpochLaneGuideRead D hg (x.tapeB z) (Fin.last k)=texEpochLaneGuideRead D hg (base.tapeB z) (Fin.last k)
  outsideB : ∀ z,z<W∨W+Int.ofNat (6*m)<z→x.tapeB z=base.tapeB z
  restored : ∀ l : Fin k,l.val<done→∀ i<m,
    texEpochIncomingSlotDatum hp E (x.tapeA (Aj+Int.ofNat i)) l=
      texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (base.tapeB (W+Int.ofNat (7*m+1)+Int.ofNat i))) l

theorem texActualDetectorFitPrefixInitial {p hRaw b k r g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (Aj W : Int) (m : Nat) (used head : Fin k→Nat)
    (base : Configuration 90 ((2*TexOriginalDirectDonorA p hRaw)) (TexEpochRecordGuideSize r*TexActualDetectorRawB p b))
    (entry : base.state=0) (atA : base.headA=Aj) (atB : base.headB=W+Int.ofNat (6*m)) :
    TexActualDetectorFitPrefixChart hp hd hh hr hg D E Aj W m used head base 0 base := by
  have no : texOriginalActualFitPrefixFailed m used head 0=false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨j,impossible,_⟩:=(texOriginalActualFitPrefixFailedRead m used head 0).mp yes
    exact (Nat.not_lt_zero _ impossible).elim
  exact ⟨by rw [no]; exact entry,atA,atB,fun _=>rfl,fun _=>rfl,fun _=>rfl,fun _=>rfl,fun _ _=>rfl,
    fun l bad=>False.elim (Nat.not_lt_zero _ bad)⟩

end TwoTapes.Physical.Preparation
