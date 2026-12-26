module
public import WindowTexActualMovingPostDecisionFromWritebackMaterial
public import WindowTexOriginalActualMovingLastDecisionRoundTrip
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual decision after the reached full moving return body.
All physical counter/right-guide readings at W-high through
Bc-1 are transferred through the exact parent-region mirror
observer, not a raw-byte hypothesis on the written W cell.
The selected cue is genuinely zero from the completed all-lane
return. Decision makes its paid out/back trip and returns the
same actual tapes, choosing ordinary versus last. -/
theorem texActualMovingReturnDecisionFromBodyMaterial {p a b k r N : Nat} (hk:0<k)
    (b0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg:0<r) (D:(Fin (k+1)  →  Bool)≃Fin r)
    (body:Table N (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (seed:Configuration N (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (bodyPaid:Nat) (before:Configuration 3 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (Aj W Bc ALo:Int) (m n u j e:Nat) (mp:0<m) (np:10≤n) (up:0<u) (uCap:u≤2*m)
    (layout:Bc=W+Int.ofNat ((n+2)*m)) (high:ALo+Int.ofNat (u-1)=Bc-2)
    (atA:(run body seed bodyPaid).headA=Aj)
    (atB:(run body seed bodyPaid).headB=W+Int.ofNat (6*m))
    (mirror:∀ z,z<Bc → texEpochMirrorRawControl hp hd hh hr
      (stationarySlotOld (texEpochRecordGuidePos hg) ((run body seed bodyPaid).tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (before.tapeB z)))
    (zero:∀ l:Fin k,∀ z,W≤z → z≤Bc+Int.ofNat e+Int.ofNat (4*m) →
      texEpochLaneGuideRead D hg ((run body seed bodyPaid).tapeB z) l.castSucc=false)
    (rightChart:∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-1 →
      decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr (before.tapeB z)=1)=decide (z=Bc-1))
    (ruler:let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
      ∀ i<u,let w:=before.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0)∧F.hi w=decide (i+1=u))
    (index:let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
      texSlotCounterValue u (fun i=>F.digit (before.tapeB (ALo+Int.ofNat i)))=j)
    (ownsA ownsB writesB : Int  →  Prop) (park:ownsA Aj)
    (corridor:∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-1 → ownsB z)
    (arith:∀ i<u,ownsB (ALo+Int.ofNat i)) (grant:writesB (W+Int.ofNat (6*m))) :
    let out:=run body seed bodyPaid
    let c:=phaseSpliceView (0:Fin 2) out
    let gr:=texEpochRecordGuidePos hg
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
    let lane:Fin k:=⟨0,hk⟩
    let guide:=fun w:Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)=>decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr w=1)
    let T:=texOriginalActualMovingLastDecisionTable (a:=TexActualSuccessShiftA p a) F D hg lane guide
    let init:=phaseSpliceOldCfg 8 (phaseSpliceOldCfg 10 c)
    let d:=((Bc-1)-c.headB).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+u
    let e₁:=((Bc-2)-c.headB).toNat+1+1
    let paid:=1+d+e₁
    let R:=run T init
    let y:=R paid
    (∀ t<paid,(R t).state≠(15:Fin 20)∧(R t).state≠(19:Fin 20)) ∧
    y.state=(if j+1=2^u then (19:Fin 20) else 15) ∧
    y.headA=Aj ∧ y.headB=c.headB ∧ y.tapeA=c.tapeA ∧ y.tapeB=c.tapeB ∧
    (∀ t≤paid,ownsA (R t).headA∧ownsB (R t).headB) ∧ j<2^u ∧ paid≤(2*n+3)*m := by
  intro out c gr F lane guide T init d e₁ paid R y
  have cA:c.headA=Aj:=atA
  have cB:c.headB=W+Int.ofNat (6*m):=atB
  have rawSame(z:Int)(hz:z<Bc) :texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (c.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (before.tapeB z)):=mirror z hz
  have counter(z:Int)(hz:z<Bc):=texCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw hg b0 hc hb hp hB hd hh hr
    (c.tapeB z) (before.tapeB z) (rawSame z hz)
  have guideSame(z:Int)(hz:z<Bc):guide (c.tapeB z)=guide (before.tapeB z):=
    congrArg (fun w:Fin 2=>decide (w=1)) (counter z hz).2.2.2
  have guideFactor:∀ x y,stationarySlotOld gr x=stationarySlotOld gr y  →  guide x=guide y:=by
    intro x y held
    unfold guide texRefinedActualFullBpRead
    rw [held]
  have zeroNow(z:Int)(lo:c.headB≤z)(hi:z≤Bc-2):texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=false:=by
    have loW:W≤z:=by rw [cB] at lo; have nn : 0≤Int.ofNat (6*m):=Int.natCast_nonneg _; omega
    have en : 0≤Int.ofNat e:=Int.natCast_nonneg _
    have mn : 0≤Int.ofNat (4*m):=Int.natCast_nonneg _
    exact zero lane z loW (by omega)
  have rightNow(z:Int)(lo:c.headB≤z)(hi:z≤Bc-1):guide (c.tapeB z)=decide (z=Bc-1):=
    (guideSame z (by omega)).trans (rightChart z (by rw [←cB]; exact lo) hi)
  have arithBefore(i:Nat)(hi:i<u) : ALo+Int.ofNat i<Bc := by
    have bound : Int.ofNat i≤Int.ofNat (u-1) := Int.ofNat_le.mpr (by omega)
    omega
  have rulerNow(i:Nat)(hi:i<u):let w:=c.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0)∧F.hi w=decide (i+1=u):=
    ⟨((counter _ (arithBefore i hi)).2.1).trans (ruler i hi).1,
      ((counter _ (arithBefore i hi)).2.2.1).trans (ruler i hi).2⟩
  have indexNow:texSlotCounterValue u (fun i=>F.digit (c.tapeB (ALo+Int.ofNat i)))=j:=by
    rw [←index]
    apply texSlotCounterValueCongr
    intro i hi
    exact (counter _ (arithBefore i hi)).1
  exact texOriginalActualMovingLastDecisionRoundTrip F D hg lane guide guideFactor c rfl Aj W Bc ALo m n u j mp np up uCap
    cA cB layout high zeroNow rightNow rulerNow indexNow ownsA ownsB writesB park
    (fun z lo hi=>corridor z (by rw [←cB]; exact lo) hi) arith (by rw [cB]; exact grant)

end TwoTapes.Physical.Preparation
