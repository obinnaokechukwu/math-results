module
public import WindowTexActualEnlargedCueCounterFromMeasuredTapesMaterial
public import WindowTexActualSelectedBpIngressShortShelfChartMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- As for the actual counter, the same cue tape's corrected parent
short shelf is a genuine projected observation of the same raw first
allocator stop. It is distinct from ordinary header digits. -/
def TexActualCueShelfRawStopEvidenceMaterial {q a b:Nat}{V:Type}
    (obs:Fin b→V) (T:Table q a b)(seed:Configuration q a b)(stop:Fin q)
    (Bp:Int)(e:Nat)(cue:Int→Fin b):Prop:=
  ∃ time:Nat,(∀ t<time,(run T seed t).state≠stop) ∧ (run T seed time).state=stop ∧
    ∀ i<e,obs (cue (Bp+Int.ofNat i))=obs ((run T seed time).tapeB (Bp+Int.ofNat i))

theorem texActualEnlargedCueShelfFromMeasuredTapesMaterial {q a p b h k:Nat}
    (hg:0<h)(h0:0<2*b)(hc:0<TexFixedArithBase b)
    (hb:0<ConsumedPackedB (TexFixedArithBase b))(hp:0<p)(hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (D:(Fin (k+1)→Bool)≃Fin h)(blocks s:Nat)(_positive:0<s)(_blocksRoom:10≤blocks)
    (Bp:Int)(raw:Table q a (TexFixedArithFullB p b))(shortLow:Fin (2*a)→Bool)
    (seed:Configuration q (2*a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (stop:Fin q)(time:Nat)
    (before reached reset cue:Int→Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)):
    let oldFull:=texActualSelectedOuterStartupTable hg raw
    let full:=texActualR6EnlargedCleanGuidedFullStartupMaterial D hg blocks raw shortLow
    let gr:=texEpochRecordGuidePos hg
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let Dp:=Bp+Int.ofNat s
    let Bc:=Dp+Int.ofNat (4*L+1+(blocks+2)*m)
    let Dleft:=Dp+Int.ofNat (2*L)-Int.ofNat (2*m)
    let n:=2*(2*m)+1
    let shelfObs:=fun w=>texRefinedActualShortShelfObservation hb hp hB hd hr (stationarySlotOld gr w)
    (∀ t<time,(run oldFull seed t).state≠stop) →
    (run oldFull seed time).state=stop →
    before=(run full seed time).tapeB →
    (∀ z,texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (reached z)=
      texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (before z)) →
    (∀ z,z<Bc-1→stationarySlotOld gr (reset z)=stationarySlotOld gr (reached z)) →
    (∀ z,(∀ j<n,z≠Dleft+Int.ofNat j)→stationarySlotOld gr (cue z)=stationarySlotOld gr (reset z)) →
    TexActualCueShelfRawStopEvidenceMaterial shelfObs oldFull seed stop Bp e cue :=by
  intro oldFull full gr L e m Dp Bc Dleft n shelfObs early hit beforeEq held resetRaw cueRaw
  have beforeRaw (z:Int):stationarySlotOld gr (before z)=stationarySlotOld gr ((run oldFull seed time).tapeB z):=by
    rw [beforeEq]
    exact (texActualR6EnlargedCleanGuidedFullStartupProjectionMaterial D hg blocks raw shortLow seed time).2.2.2.2.2 z
  have mFit:m≤L:=Nat.pow_le_pow_right (by decide:0<2) (by dsimp only [e]; unfold texShortExponent; omega)
  have eFit:e≤s:=by dsimp only [e]; unfold texShortExponent; omega
  have two:Int.ofNat (2*m)≤Int.ofNat (2*L):=Int.ofNat_le.mpr (Nat.mul_le_mul_left _ mFit)
  have left:Dp≤Dleft:=by dsimp only [Dleft]; omega
  have DpBc:Dp<Bc-1:=by
    dsimp only [Bc]
    have bound:2≤4*L+1+(blocks+2)*m:=by
      have lp:0<L:=Nat.two_pow_pos _
      omega
    have cast:(2:Int)≤Int.ofNat (4*L+1+(blocks+2)*m):=Int.ofNat_le.mpr bound
    omega
  refine ⟨time,early,hit,?_⟩
  intro i hi
  let z:=Bp+Int.ofNat i
  have zBelow:z<Dp:=by
    dsimp only [z,Dp]
    exact Int.add_lt_add_left (Int.ofNat_lt.mpr (hi.trans_le eFit)) Bp
  have zRaw:stationarySlotOld gr (cue z)=stationarySlotOld gr (reached z):=
    (cueRaw z (fun j _=>ne_of_lt (zBelow.trans_le (left.trans (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le j))))))).trans
      (resetRaw z (zBelow.trans DpBc))
  have cueEq:shelfObs (cue z)=shelfObs (reached z):=congrArg (texRefinedActualShortShelfObservation hb hp hB hd hr) zRaw
  have bpEq:shelfObs (reached z)=shelfObs (before z):=
    congrArg (fun t=>t.2.2.1) (held z)
  have orig:shelfObs (before z)=shelfObs ((run oldFull seed time).tapeB z):=
    congrArg (texRefinedActualShortShelfObservation hb hp hB hd hr) (beforeRaw z)
  exact cueEq.trans (bpEq.trans orig)

end TwoTapes.Physical.Preparation
