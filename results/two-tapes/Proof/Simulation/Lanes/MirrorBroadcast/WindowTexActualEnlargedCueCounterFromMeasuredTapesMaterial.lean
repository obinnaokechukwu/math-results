module
public import WindowTexActualR6EnlargedCleanGuidedFullStartupProjectionMaterial
public import WindowTexActualFirstCueCounterCustodyMaterial
public import WindowTexActualCueCounterRawStopEvidenceMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Small observed-counter evidence constructor. It consumes actual
old first-hit, the new guided projection, the physical Bp protected
fields and same child/reset and cue raw exterior. Its result is a
single named evidence proposition at the exact supplied cue tape. -/
theorem texActualEnlargedCueCounterFromMeasuredTapesMaterial {q a p b h k : Nat}
    (hg:0<h) (h0:0<2*b) (hc:0<TexFixedArithBase b)
    (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (D:(Fin (k+1)→Bool)≃Fin h) (blocks s : Nat) (positive:0<s) (blocksRoom:10≤blocks)
    (Bp:Int) (raw:Table q a (TexFixedArithFullB p b)) (shortLow:Fin (2*a)→Bool)
    (seed:Configuration q (2*a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (stop:Fin q) (time:Nat)
    (before reached reset cue:Int→Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) :
    let oldFull:=texActualSelectedOuterStartupTable hg raw
    let full:=texActualR6EnlargedCleanGuidedFullStartupMaterial D hg blocks raw shortLow
    let gr:=texEpochRecordGuidePos hg
    let L:=2^s
    let m:=2^texShortExponent s
    let u:=texShortScale s
    let Dp:=Bp+Int.ofNat s
    let Bc:=Dp+Int.ofNat (4*L+1+(blocks+2)*m)
    let ALo:=Bc-2-Int.ofNat (u-1)
    let Dleft:=Dp+Int.ofNat (2*L)-Int.ofNat (2*m)
    let n:=2*(2*m)+1
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    (∀ t<time,(run oldFull seed t).state≠stop) →
    (run oldFull seed time).state=stop →
    before=(run full seed time).tapeB →
    (∀ z,texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (reached z)=
      texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (before z)) →
    (∀ z,z<Bc-1 → stationarySlotOld gr (reset z)=stationarySlotOld gr (reached z)) →
    (∀ z,(∀ j<n,z≠Dleft+Int.ofNat j) → stationarySlotOld gr (cue z)=stationarySlotOld gr (reset z)) →
    TexActualCueCounterRawStopEvidenceMaterial F oldFull seed stop ALo u cue :=by
  intro oldFull full gr L m u Dp Bc ALo Dleft n F early hit beforeEq held resetRaw cueRaw
  have beforeRaw : ∀ z,stationarySlotOld gr (before z)=stationarySlotOld gr ((run oldFull seed time).tapeB z):=by
    intro z
    rw [beforeEq]
    exact (texActualR6EnlargedCleanGuidedFullStartupProjectionMaterial D hg blocks raw shortLow seed time).2.2.2.2.2 z
  have counterHeld:=texActualFirstCueCounterCustodyMaterial hg h0 hc hb hp hB hd hr
    ((run oldFull seed time).tapeB) before reached reset cue s blocks positive blocksRoom Bp beforeRaw held resetRaw cueRaw
  exact ⟨time,early,hit,counterHeld⟩

end TwoTapes.Physical.Preparation
