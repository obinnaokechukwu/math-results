module
public import WindowTexActualConcreteMovingSuccessCounterFactorsMaterial
public import WindowTexActualMovingSuccessCorridorCoordinatesMaterial
public import WindowTexActualMovingCausalPrefixPacketMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- True successful continuation: actual wall and saved cell are
separate from all actual arithmetic cells. The native raw F.oldWord
and local mirror custody jointly preserve the original outer guide
and independent left tag; the actual saved tag is cleared. -/
theorem texActualMovingSuccessNextBChartMaterial {b p h k g:Nat}
    (h0:0<2*b)(hc:0<TexFixedArithBase b)(hb:0<ConsumedPackedB (TexFixedArithBase b))(hp:0<p)(hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))(hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg:0<h)
    (D:(Fin (k+1) → Bool)≃Fin h)(E:Fin p≃(Fin k → Fin g×Bool))(lane:Fin k)
    (W Bp Bc ALo:Int)(m u:Nat)
    (before after:Int → Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (mp:0<m)(up:0<u)(above:W+Int.ofNat (8*m)<ALo)
    (signRoom:∀l:Fin k,W+Int.ofNat (8*m+1+l.val)<ALo)
    (arithTop:ALo+Int.ofNat (u-1)=Bc-2) :
    let H:=W+Int.ofNat (6*m)
    let saved:=W+Int.ofNat (7*m+1)
    let gr:=texEpochRecordGuidePos hg
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    let guide:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))
    (∀ z,z<ALo → stationarySlotOld gr (after z)=stationarySlotOld gr (before z)) → (∀ z,z<ALo → ∀ l,l≠lane.castSucc → texEpochLaneGuideRead D hg (after z) l=texEpochLaneGuideRead D hg (before z) l) → (∀ z,z<ALo → z≠saved → texEpochRecordLeftRead hg (after z)=texEpochRecordLeftRead hg (before z)) → (∀ z,z≠H → z≠saved → F.oldWord (after z)=F.oldWord (before z)) → (∀ z,z≠H → z≠saved → (∀i<u,z≠ALo+Int.ofNat i) → after z=before z) → texEpochRecordLeftRead hg (after saved)=false → (∀z,H≤z → z≤Bc-2 → texEpochLaneGuideRead D hg (after z) lane.castSucc=false) → (∀l:Fin k,∀z,H≤z → z≤Bc-2 → texEpochLaneGuideRead D hg (before z) l.castSucc=false) → (∀ z,W≤z → z≤Bc-2 → z≠saved → texEpochRecordLeftRead hg (before z)=decide (z=W)) → (∀ z,W≤z → z≤W+Int.ofNat (8*m) → texEpochLaneGuideRead D hg (before z) (Fin.last k)=decide (z=H)) → (∀ z,W≤z → z≤Bc-1 → guide (before z)=decide (z=Bc-1)) → (∀ z,Bp≤z → z≤Bc-2 → guide (before z)=decide (z=Bp)) → (∀ z,guide (after z)=guide (before z)) ∧
    (∀z,W≤z → z≤Bc-2 → texEpochRecordLeftRead hg (after z)=decide (z=W)) ∧
    (∀z,W≤z → z≤W+Int.ofNat (8*m) → texEpochLaneGuideRead D hg (after z) (Fin.last k)=decide (z=H)) ∧
    (∀l:Fin k,∀z,H≤z → z≤Bc-2 → texEpochLaneGuideRead D hg (after z) l.castSucc=false) ∧
    (∀l:Fin k,texEpochLaneGuideRead D hg (after (W+Int.ofNat (8*m+1+l.val))) (Fin.last k)=
      texEpochLaneGuideRead D hg (before (W+Int.ofNat (8*m+1+l.val))) (Fin.last k)) ∧
    (∀z,z<W∨Bc≤z → after z=before z) ∧
    (∀ l i,i≤6*m → texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld gr (after (W+Int.ofNat i))) l=
      texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld gr (before (W+Int.ofNat i))) l) :=by
  intro H saved gr F guide raw others left old exterior clear zero beforeZero beforeLeft beforeWall _beforeRight _beforeHome
  have hLe:W≤H:=Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
  have savedLe:W<saved:=by
    have p:Int.ofNat 0 < Int.ofNat (7*m+1):=Int.ofNat_lt.mpr (Nat.succ_pos _)
    change 0<Int.ofNat (7*m+1) at p
    exact Int.lt_add_of_pos_right W p
  have hBelow:H<ALo:=(Int.add_le_add_left (Int.ofNat_le.mpr (show 6*m≤8*m by omega)) W).trans_lt above
  have sBelow:saved<ALo:=(Int.add_le_add_left (Int.ofNat_le.mpr (show 7*m+1≤8*m by omega)) W).trans_lt above
  have factors:=texActualConcreteMovingSuccessCounterFactorsMaterial h0 hc hb hp hB hd hr hg
  have payload(z:Int)(h:z≠H)(s:z≠saved):
      stationarySlotPayload gr (after z)=stationarySlotPayload gr (before z):=by
    have f:=factors.2.2.2.1
    rw [f (after z),f (before z),old z h s]
  have guideHeld(z:Int):guide (after z)=guide (before z):=by
    by_cases noH:z=H
    · subst z; exact factors.2.2.2.2 _ _ (raw H hBelow)
    · by_cases s:z=saved
      · subst z; exact factors.2.2.2.2 _ _ (raw saved sBelow)
      · let readGuide:=fun w:Fin (TexEpochRecordGuideSize h*(8*(2*(p*(4*(4*(4*(4*(2*b)))))))))=>
          decide (stationarySlotPayload (h:=4) (by decide:0<2)
            (stationarySlotPayload (by decide:0<8) (stationarySlotOld gr w))=(1:Fin 2))
        have leftEq:guide (after z)=readGuide (F.oldWord (after z)):=factors.1 (after z)
        have rightEq:guide (before z)=readGuide (F.oldWord (before z)):=factors.1 (before z)
        exact leftEq.trans ((congrArg readGuide (old z noH s)).trans rightEq.symm)
  have lastNe:(Fin.last k:Fin (k+1))≠lane.castSucc:=by
    intro eq
    have val:=congrArg Fin.val eq
    change k=lane.val at val
    omega
  refine ⟨guideHeld,?_,?_,?_,?_,?_,?_⟩
  · intro z lo hi
    by_cases s:z=saved
    · subst z; rw [clear,decide_eq_false (ne_of_gt savedLe)]
    · by_cases near:z<ALo
      · exact (left z near s).trans (beforeLeft z lo hi s)
      · have h:z≠H:=by omega
        have same:texEpochRecordLeftRead hg (after z)=texEpochRecordLeftRead hg (before z):=by
          unfold texEpochRecordLeftRead
          rw [payload z h s]
        exact same.trans (beforeLeft z lo hi s)
  · intro z lo hi
    exact (others z (hi.trans_lt above) (Fin.last k) lastNe).trans (beforeWall z lo hi)
  · intro l z lo hi
    by_cases same:l=lane
    · subst l; exact zero z lo hi
    · have ne:l.castSucc≠lane.castSucc:=fun eq=>same (Fin.ext (congrArg (fun v:Fin (k+1)=>v.val) eq))
      by_cases h:z=H
      · subst z; exact (others H hBelow l.castSucc ne).trans (beforeZero l H lo hi)
      · by_cases s:z=saved
        · subst z; exact (others saved sBelow l.castSucc ne).trans (beforeZero l saved lo hi)
        · have held:texEpochLaneGuideRead D hg (after z) l.castSucc=texEpochLaneGuideRead D hg (before z) l.castSucc:=by
            unfold texEpochLaneGuideRead texEpochRecordGuideRead
            rw [payload z h s]
          exact held.trans (beforeZero l z lo hi)
  · intro l
    exact others _ (signRoom l) (Fin.last k) lastNe
  · intro z off
    have nn:0≤Int.ofNat (u-1):=Int.ofNat_le.mpr (Nat.zero_le _)
    have high:ALo≤Bc-2:=by omega
    have Htop:H<Bc:=hBelow.trans_le (show ALo≤Bc by omega)
    have savedTop:saved<Bc:=sBelow.trans_le (show ALo≤Bc by omega)
    have arithOff(i:Nat)(hi:i<u):z≠ALo+Int.ofNat i:=by
      have v:Int.ofNat i≤Int.ofNat (u-1):=Int.ofNat_le.mpr (by omega)
      have nn:0≤Int.ofNat i:=Int.ofNat_le.mpr (Nat.zero_le _)
      omega
    exact exterior z (by omega) (by omega) arithOff
  · intro l i hi
    have off:W+Int.ofNat i<ALo:=(Int.add_le_add_left (Int.ofNat_le.mpr (show i≤8*m by omega)) W).trans_lt above
    rw [raw _ off]

end TwoTapes.Physical.Preparation
