module
public import WindowTexActualSelectedEnlargedCue79FromInputReceiptMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual enlarged local cue79 measured ready cut: exact
positive paid clock, firstness of both real terminal modes,
and the attained terminal from its native actual selected
consumer. Logical lanes unchanged, independent physical
blocks in the true geometry. No predicted execution. -/
theorem texActualSelectedEnlargedCue79ReadyCutMaterial {a b p h k g K : Nat}
    (hk : 0<k) (G : (Fin (k+1)→Bool)≃Fin h) (hg : 0<h)
    (hp : 0<p) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (E : Fin p≃(Fin k→Fin g×Bool))
    (c : Configuration 3 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (entry : c.state=0) (s blocks : Nat) (positive : 0<s) (Kroom : 8≤K) (Bp : Int)
    (logical : TexActualVirtualRecordMaterial k g)
    (reached : Int→Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (ownsA ownsB writesA writesB : Int→Prop) :
    TexActualSelectedEnlargedCue79InputReceiptMaterial (K:=K) hg hp h0 hc hb hB hN hw ha hA hd hh hr E c s blocks Bp logical reached ownsA ownsB writesA writesB →
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let Bc:=Bp+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
    let Dp:=Bp+Int.ofNat s
    let _gr:=texEpochRecordGuidePos hg
    let _bp:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=1)
    let _lowCap:=fun w=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    let _highCap:=fun w=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    let T:=texActualFirstReturnSelectedCue79TableMaterial hk G hg hp h0 hc hb hB hN hw ha hA hd hh hr E
    let seed:=phaseSpliceOldCfg 67 (phaseSpliceOldCfg 7 (phaseSpliceOldCfg 2 c))
    let n:=2*(2*m)+1
    let Dleft:=Dp+Int.ofNat (2*L)-Int.ofNat (2*m)
    let Dhigh:=Dleft+Int.ofNat (2*(2*m))
    let capPaid:=2+m+(m+m+2)
    let stagePaid:=(if e=0 then 1 else e)+n+n
    let destPaid:=((2+((Bc-2-Bp).toNat+1)+s)+((4*L+1)+(4*L+1-2*L)))+(n+n)
    let homePaid:=n+((Dhigh-Bp).toNat+1)+s
    let paid:=capPaid+(1+(stagePaid+(if e=0 then 0 else 1+e)+(destPaid+n+homePaid)))
    let out:=run T seed paid
    0<paid ∧ TexOriginalMeasuredWriteBank T seed paid out ownsA ownsB ∧
    (∀ t<paid,(run T seed t).state≠44 ∧ (run T seed t).state≠78) ∧
    ((run T seed paid).state=44 ∨ (run T seed paid).state=78) :=by
  intro input L e m Bc Dp gr _bp _lowCap _highCap T seed n Dleft Dhigh capPaid stagePaid destPaid homePaid paid out
  have fields:=texActualSelectedEnlargedCue79FromInputReceiptMaterial hk G hg hp h0 hc hb hB ha0 hN hw ha hA hd hh hr E c entry s blocks positive Kroom Bp logical reached ownsA ownsB writesA writesB input
  have capPositive : 0<capPaid :=by
    change 0<2+m+(m+m+2)
    exact Nat.lt_of_lt_of_le (by decide : 0<2) (Nat.le_trans (Nat.le_add_right 2 m) (Nat.le_add_right (2+m) (m+m+2)))
  have positivePaid : 0<paid :=by
    change 0<capPaid+(1+(stagePaid+(if e=0 then 0 else 1+e)+(destPaid+n+homePaid)))
    exact Nat.lt_of_lt_of_le capPositive (Nat.le_add_right _ _)
  have actual : TexOriginalMeasuredWriteBank T seed paid out ownsA ownsB:=fields.1
  have early : ∀ t<paid,(run T seed t).state≠44 ∧ (run T seed t).state≠78:=fields.2.2.2.1
  have stop : (run T seed paid).state=44 ∨ (run T seed paid).state=78 :=by
    by_cases ez:e=0
    · exact Or.inl ((fields.2.2.1).trans (ite_eq_left ez))
    · exact Or.inr ((fields.2.2.1).trans (ite_eq_right ez))
  exact ⟨positivePaid,actual,early,stop⟩

end TwoTapes.Physical.Preparation
