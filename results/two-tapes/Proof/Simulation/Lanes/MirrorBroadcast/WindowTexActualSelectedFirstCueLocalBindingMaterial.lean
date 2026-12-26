module
public import WindowTexActualSelectedEnlargedCue79FirstOrderMeasuredMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact measured local cue-only mounting equality of the actual same physical A/B/head fields at the true local cue clock; no actual comparator or later configuration assumed. -/
def TexActualSelectedFirstCueLocalBindingMaterial {Q a b p h k g : Nat}
    (hk : 0<k) (G : (Fin (k+1)→Bool)≃Fin h) (hg : 0<h)
    (hp : 0<p) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (E : Fin p≃(Fin k→Fin g×Bool))
    (before cue : Configuration Q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (s blocks : Nat) (Bp : Int) : Prop :=
    let c:=phaseSpliceView (0:Fin 3) before
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let Bc:=Bp+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
    let Dp:=Bp+Int.ofNat s
    let cueTable:=texActualFirstReturnSelectedCue79TableMaterial hk G hg hp h0 hc hb hB hN hw ha hA hd hh hr E
    let cueSeed:=phaseSpliceOldCfg 67 (phaseSpliceOldCfg 7 (phaseSpliceOldCfg 2 c))
    let n:=2*(2*m)+1
    let Dleft:=Dp+Int.ofNat (2*L)-Int.ofNat (2*m)
    let Dhigh:=Dleft+Int.ofNat (2*(2*m))
    let capPaid:=2+m+(m+m+2)
    let stagePaid:=(if e=0 then 1 else e)+n+n
    let destPaid:=((2+((Bc-2-Bp).toNat+1)+s)+((4*L+1)+(4*L+1-2*L)))+(n+n)
    let homePaid:=n+((Dhigh-Bp).toNat+1)+s
    let cuePaid:=capPaid+(1+(stagePaid+(if e=0 then 0 else 1+e)+(destPaid+n+homePaid)))
    let cueOut:=run cueTable cueSeed cuePaid
    cue.tapeB=cueOut.tapeB ∧ cue.tapeA=cueOut.tapeA ∧ cue.headA=cueOut.headA ∧ cue.headB=cueOut.headB

end TwoTapes.Physical.Preparation
