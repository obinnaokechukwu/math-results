module
public import WindowTexActualMovingPostDecisionFromWritebackMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact attained last-decision physical configuration, on the
same actual writeback and native fixed decision table. -/
def texActualConcreteMovingPostDecisionReachedMaterial {p a b k g r : Nat} (hk:0<k)
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (b0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg:0<r) (D:(Fin (k+1) → Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g)
    (base:Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (resetPaid:Nat) (A1 D0 W Bc ALo:Int) (trail:Fin k → Int) (L K m n u:Nat)
    (reverse:Fin k → Bool) (counts:Fin k → Nat → Nat) :
    Configuration 20 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b) :=
  let post:=texActualR6ConcreteMovingPostBanksMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E
  let out:=texActualConcreteMovingPostWritebackReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid A1 D0 W trail L K m n reverse counts
  let c:=phaseSpliceView (0:Fin 2) out
  let seed:=phaseSpliceOldCfg 8 (phaseSpliceOldCfg 10 c)
  let d:=((Bc-1)-c.headB).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+u
  let e:=((Bc-2)-c.headB).toNat+1+1
  run post.decision seed (1+d+e)

/-- The two genuine final post routes, chosen by the actual measured
decision's attained terminal. Retains the physical counter and Bp
guide from the original pre-reset chart; no future home chart is
assumed. Each selected branch uses the original exact paid bank. -/
theorem texActualMovingPostHomesAfterDecisionMaterial {p a b k g r : Nat} (hk:0<k)
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (b0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg:0<r) (D:(Fin (k+1) → Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g)
    (base:Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (resetPaid:Nat) (A1 D0 W Bc ALo Bp:Int) (trail:Fin k → Int) (L K m n N u j s:Nat)
    (reverse:Fin k → Bool) (counts:Fin k → Nat → Nat)
    (mp:0<m) (np:10≤N) (up:0<u) (uCap:u≤2*m)
    (layout:Bc=W+Int.ofNat ((N+2)*m)) (high:ALo+Int.ofNat (u-1)=Bc-2)
    (resetHeld:let G:=texCanonicalActualCountdownLens hk hg b0 hc hb hp hB hd hh hr E
      let mid:=texActualConcreteMovingPostResetReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid
      ∀ v,G.oldWord (mid.tapeB v)=G.oldWord (base.tapeB v))
    (wallRaw:let mid:=texActualConcreteMovingPostResetReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid
      let wallOut:=texActualConcreteMovingPostWallReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid W m
      ∀ v,stationarySlotOld (texEpochRecordGuidePos hg) (wallOut.tapeB v)=stationarySlotOld (texEpochRecordGuidePos hg) (mid.tapeB v))
    (writebackMirror:let wallOut:=texActualConcreteMovingPostWallReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid W m
      let out:=texActualConcreteMovingPostWritebackReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid A1 D0 W trail L K m n reverse counts
      ∀ v,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB v))=
        texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (wallOut.tapeB v)))

    (decisionState:(texActualConcreteMovingPostDecisionReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid A1 D0 W Bc ALo trail L K m n u reverse counts).state=(if j+1=2^u then (19:Fin 20) else 15))
    (decisionA:(texActualConcreteMovingPostDecisionReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid A1 D0 W Bc ALo trail L K m n u reverse counts).headA=A1)
    (decisionB:(texActualConcreteMovingPostDecisionReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid A1 D0 W Bc ALo trail L K m n u reverse counts).headB=W+Int.ofNat (6*m))
    (decisionTapeB:(texActualConcreteMovingPostDecisionReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid A1 D0 W Bc ALo trail L K m n u reverse counts).tapeB=(texActualConcreteMovingPostWritebackReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid A1 D0 W trail L K m n reverse counts).tapeB)
    (rightChart:∀ v,W+Int.ofNat (6*m)≤v → v≤Bc-1 →
      decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr (base.tapeB v)=1)=decide (v=Bc-1))
    (homeChart:∀ v,Bp≤v → v≤Bc-2 →
      decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr (base.tapeB v)=1)=decide (v=Bp))
    (ruler:let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
      ∀ i<u,let w:=base.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0)∧F.hi w=decide (i+1=u))

    (homeLayout:W=Bp+Int.ofNat s+Int.ofNat (4*L)+1)
    (ownsA ownsB:Int → Prop) (park:ownsA A1)
    (corridor:∀ v,W+Int.ofNat (6*m)≤v → v≤Bc-1 → ownsB v)
    (arith:∀ i<u,ownsB (ALo+Int.ofNat i))
    (homeLease:∀ v,Bp≤v → v≤Bc-2 → ownsB v) :
    let out:=texActualConcreteMovingPostDecisionReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid A1 D0 W Bc ALo trail L K m n u reverse counts
    let c:=phaseSpliceView (0:Fin 2) out
    let gr:=texEpochRecordGuidePos hg
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
    let guide:=fun w:Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)=>decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr w=1)
    (out.state=(15:Fin 20) ∧ j+1≠2^u ∧
      ReadOnlyBankRun (texOriginalActualMovingFailedReanchorTable (a:=TexActualSuccessShiftA p a) F guide)
        (phaseSpliceOldCfg 4 c)
        (((Bc-1)-c.headB).toNat+1+(1+((Bc-1)-1-ALo).toNat+1))
        texOriginalActualMovingFailedReanchorStop A1 ALo ownsA ownsB) ∨
    (out.state=(19:Fin 20) ∧ j+1=2^u ∧
      ReadOnlyBankRun (texOriginalActualMovingLastHomeTable (a:=TexActualSuccessShiftA p a) guide) c
        (s+4*L+1+6*m+1) texOriginalActualMovingLastHomeStop A1 Bp ownsA ownsB) := by
  intro out c gr F guide
  let mid:=texActualConcreteMovingPostResetReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid
  let written:=texActualConcreteMovingPostWritebackReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid A1 D0 W trail L K m n reverse counts
  have cA:c.headA=A1:=decisionA
  have cB:c.headB=W+Int.ofNat (6*m):=decisionB
  have same:c.tapeB=written.tapeB:=decisionTapeB
  have normalized(v:Int):=texActualConcreteCountdownNormalizedObserversMaterial hk hg b0 hc hb hp hB hd hh hr E
    (mid.tapeB v) (base.tapeB v) (resetHeld v)
  have rawSame(v:Int):texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (c.tapeB v))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (base.tapeB v)):=by
    rw [same]
    exact (writebackMirror v).trans ((congrArg (texEpochMirrorRawControl hp hd hh hr) (wallRaw v)).trans
      (normalized v).2.2.2.2.2.2.2.2.1)
  have counter(v:Int):=texCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw hg b0 hc hb hp hB hd hh hr
    (c.tapeB v) (base.tapeB v) (rawSame v)
  have guideSame(v:Int):guide (c.tapeB v)=guide (base.tapeB v):=
    congrArg (fun w:Fin 2=>decide (w=1)) (counter v).2.2.2
  have rightNow(v:Int)(lo:c.headB≤v)(hi:v≤Bc-1):guide (c.tapeB v)=decide (v=Bc-1):=
    (guideSame v).trans (rightChart v (by rw [←cB]; exact lo) hi)
  have rulerNow(i:Nat)(hi:i<u):let w:=c.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0)∧F.hi w=decide (i+1=u):=
    ⟨((counter _).2.1).trans (ruler i hi).1,((counter _).2.2.1).trans (ruler i hi).2⟩
  by_cases last:j+1=2^u
  · right
    have line:12*m≤(N+2)*m:=Nat.mul_le_mul_right m (by omega)
    have strict:6*m+1<(N+2)*m:=by omega
    have cast:Int.ofNat (6*m+1)=Int.ofNat (6*m)+1:=(Int.ofNat_add_ofNat _ _).symm
    have ln:Int.ofNat (6*m+1)<Int.ofNat ((N+2)*m):=Int.ofNat_lt.mpr strict
    rw [cast] at ln
    have inside:W+Int.ofNat (6*m)<Bc-1:=by rw [layout]; omega
    refine ⟨?_,last,?_⟩
    · simpa [last] using decisionState
    · exact texOriginalActualMovingLastHome guide c rfl A1 Bp Bc W L m s cA cB homeLayout inside
        (fun v lo hi=>(guideSame v).trans (homeChart v lo hi)) ownsA ownsB park homeLease
  · left
    refine ⟨?_,last,?_⟩
    · simpa [last] using decisionState
    · exact (texOriginalActualMovingFailedReanchor F guide c rfl A1 W Bc ALo m N u mp np up uCap cA cB layout high
        rightNow rulerNow ownsA ownsB park (fun v lo hi=>corridor v (by rw [←cB]; exact lo) hi) arith).1

end TwoTapes.Physical.Preparation
