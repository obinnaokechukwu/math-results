module
public import WindowTexActualAllMovingWritebackPrefixMaterial
public import WindowTexActualMovingWritebackPaddedLaneMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One actual fixed logical lane advances the causal writeback
prefix using only the reached predecessor physical tape and original
same paid padded lane. All source observations derive from the
prefix field and raw exterior preservation. -/
theorem texActualAllMovingWritebackAdvanceMaterial {p a b k g r q : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (reverse : Fin k → Bool)
    (c : Configuration (texOriginalActualMovingWritebackUniformCount k) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (A1 D0 W : Int) (trail:Fin k → Int) (L K m slots n : Nat)
    (mp:0<m) (Kp:8≤K) (stopLive:1+n<slots)
    (layout:W=D0+Int.ofNat (4*L)+1)
    (signRead:∀lane:Fin k,texEpochLaneGuideRead D hg (c.tapeB (W+Int.ofNat (8*m+1+lane.val))) (Fin.last k)=reverse lane)
    (firstShort:∀i<m,let w:=c.tapeA (A1+Int.ofNat i); rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0)∧rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m))
    (counts:Fin k → Nat → Nat) (countLe:∀lane i,i<n → counts lane i≤m)
    (putFirst putLater:Fin (TexActualSuccessShiftA p a) → Bool → Bool → Fin (TexActualSuccessShiftA p a))
    (allocatedSeed:Configuration 6 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (allocated:Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (allocatedOrigin:allocatedSeed.headA=A1)
    (guides:TexFrameSlotsActualPaintedGuides K m putFirst putLater allocatedSeed slots allocated)
    (readFirst:∀y l h,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (putFirst y l h)))=l)
    (readLater:∀y l h,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (putLater y l h)))=l)
    (guideHeld:∀z,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (c.tapeA z)))=
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (allocated.tapeA z))))
    (chart:TexActualMovingPostParentLowChartMaterial A1 slots K m
      (fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))) c)
    (flags:∀i≤n,texEpochSlotOneWindowCap (c.tapeA (A1+Int.ofNat ((1+i)*(K*m))))=decide (i=n))
    (short:∀i<n,∀t<m,rulerHighBit (texActualDetectorFixedShortRead hp ha hA
      (c.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)))=decide (t+1=m))
    (valid:∀lane:Fin k,∀i<n,∀t<m,(texEpochIncomingSlotDatum hp E (c.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) lane).2=decide (t<counts lane i))
    (cap:∀i≤6*m,texEpochSlotOneWindowCap (c.tapeA (A1+Int.ofNat i))=decide (i=6*m))
    (home:∀z,A1≤z → (z≤A1+Int.ofNat ((1+n)*(K*m))∨z≤A1+Int.ofNat (6*m)) →
      texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (c.tapeA z)=decide (z=A1))
    (wLeft:∀lane:Fin k,∀z,W≤z → z≤W+Int.ofNat (8*m+1+lane.val) → texEpochRecordLeftRead hg (c.tapeB z)=decide (z=W))
    (sLeft:∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochRecordLeftRead hg (c.tapeB z)=decide (z=D0))
    (wWall:∀z,W≤z → z≤W+Int.ofNat (6*m) → texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (clear:∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=false)
    (trailChart:∀lane:Fin k,∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=decide (z=trail lane))
    (inside:∀lane:Fin k,∀d≤texOriginalActualEmittedCount (counts lane) n+6*m,D0≤texWindowTemplateBAddress (reverse lane) (trail lane) d∧
      texWindowTemplateBAddress (reverse lane) (trail lane) d≤D0+Int.ofNat (4*L))
    (ownsA ownsB writesA writesB:Int → Prop)
    (leaseA:∀i<slots,∀t<K*m,ownsA (A1+Int.ofNat (i*(K*m)+t)))
    (homeLease:∀z,A1≤z → (z≤A1+Int.ofNat ((1+n)*(K*m))∨z≤A1+Int.ofNat (6*m)) → ownsA z)
    (stageGrant:∀i≤6*m,writesA (A1+Int.ofNat i))
    (leaseB:∀lane:Fin k,∀z,D0≤z → z≤W+Int.ofNat (8*m+1+lane.val) → ownsB z)
    (grant:∀lane:Fin k,∀d≤texOriginalActualEmittedCount (counts lane) n+6*m,writesB (texWindowTemplateBAddress (reverse lane) (trail lane) d))
    (lane:Fin k) (x:Configuration (texOriginalActualMovingWritebackUniformCount k) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (inv:TexActualAllMovingWritebackPrefixMaterial hp hd hh hr hg E reverse A1 D0 W trail L K m n counts c lane.val x) :
    let qn:=texOriginalActualMovingWritebackUniformCount k
    let pStop:Fin qn:=⟨qn-2,by unfold qn texOriginalActualMovingWritebackUniformCount; omega⟩
    let nStop:Fin qn:=⟨qn-1,by unfold qn texOriginalActualMovingWritebackUniformCount; omega⟩
    let bank:=texOriginalActualMovingWritebackPaddedLane h0 hN hw ha hA hp hd hh hr hg D E lane
    let cost:=texOriginalActualMovingWritebackLanePaid lane.val m K L n A1 D0 W (trail lane) (reverse lane) (counts lane)
    let out:=run bank x cost
    (∀t<cost,(run bank x t).state≠pStop∧(run bank x t).state≠nStop)∧
    (out.state=pStop∨out.state=nStop)∧
    (∀t≤cost,ownsA (run bank x t).headA∧ownsB (run bank x t).headB)∧
    TexActualAllMovingWritebackPrefixMaterial hp hd hh hr hg E reverse A1 D0 W trail L K m n counts c (lane.val+1)
      (phaseSpliceView (⟨0,by unfold qn texOriginalActualMovingWritebackUniformCount; omega⟩:Fin qn) out) := by
  intro qn pStop nStop bank cost out
  have ADataAway(i t:Nat):∀d≤6*m,A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t≠A1+Int.ofNat d:=by
    intro d dh eq
    have width:8*m≤K*m:=Nat.mul_le_mul_right m Kp
    have base:K*m≤(1+i)*(K*m):=by rw [Nat.add_mul,Nat.one_mul]; omega
    change A1+(((1+i)*(K*m):Nat):Int)+(t:Int)=A1+(d:Int) at eq
    omega
  unfold TexActualAllMovingWritebackPrefixMaterial at inv ⊢
  obtain ⟨mode,atAX,atBX,oldEmit,oldRemain,pending,ext,outer,raw,prot,outside⟩:=inv
  let view:=phaseSpliceView (0:Fin 2) x
  have af(z:Int):=texActualMovingStageObserversHeldMaterial hN hw ha hA hp (x.tapeA z) (c.tapeA z) (prot z)
  have bf(z:Int):texEpochRecordLeftRead hg (x.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z):=by unfold texEpochRecordLeftRead; rw [outer z]
  have gf(z:Int)(j:Fin (k+1)):texEpochLaneGuideRead D hg (x.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j:=by unfold texEpochLaneGuideRead texEpochRecordGuideRead; rw [outer z]
  have nextChart:TexActualMovingPostParentLowChartMaterial A1 slots K m
    (fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))) view:=by
    intro i hi t ht
    change rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (x.tapeA (A1+Int.ofNat (i*(K*m)+t)))))=decide (t=0)
    rw [(af _).2.1]
    exact chart i hi t ht
  have result:=texActualMovingWritebackPaddedLaneMeasuredMaterial h0 hN hw ha hA hp hd hh hr hg D E lane (reverse lane)
    view rfl A1 D0 W (W+Int.ofNat (8*m+1+lane.val)) (trail lane) L K m slots n mp (by omega) stopLive
    atAX atBX layout rfl ((gf _ _).trans (signRead lane))
    (fun i hi=>by
      change rulerLowBit (texActualDetectorFixedShortRead hp ha hA (x.tapeA (A1+Int.ofNat i)))=decide (i=0)∧
        rulerHighBit (texActualDetectorFixedShortRead hp ha hA (x.tapeA (A1+Int.ofNat i)))=decide (i+1=m)
      rw [(af _).1]
      exact firstShort i hi)
    (counts lane) (fun i hi=>countLe lane i hi)
    putFirst putLater allocatedSeed allocated allocatedOrigin guides readFirst readLater
    (fun z=>by
      change rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (x.tapeA z)))=_
      rw [(af z).2.1]
      exact guideHeld z)
    nextChart
    (fun i hi=>((af _).2.2).trans (flags i hi))
    (fun i hi t ht=>by
      change rulerHighBit (texActualDetectorFixedShortRead hp ha hA (x.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)))=decide (t+1=m)
      rw [(af _).1]
      exact short i hi t ht)
    (fun i hi t ht=>by
      change (texEpochIncomingSlotDatum hp E (x.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) lane).2=decide (t<counts lane i)
      rw [outside _ (ADataAway i t)]
      exact valid lane i hi t ht)
    (fun i hi=>((af _).2.2).trans (cap i hi))
    (fun z lo hi=>by
      change texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (x.tapeA z)=decide (z=A1)
      unfold texActualRetainedOriginReadMaterial
      rw [(af z).2.1]
      exact home z lo hi)
    (fun z lo hi=>(bf z).trans (wLeft lane z lo hi))
    (fun z lo hi=>(bf z).trans (sLeft z lo hi))
    (fun z lo hi=>(gf z _).trans (wWall z lo hi))
    (fun z lo hi=>(gf z _).trans (clear z lo hi))
    (fun z lo hi=>(gf z _).trans (trailChart lane z lo hi))
    (inside lane) ownsA ownsB writesA writesB leaseA homeLease stageGrant (leaseB lane) (grant lane)
  have state0:x.state=(⟨0,by unfold texOriginalActualMovingWritebackUniformCount; omega⟩:Fin (texOriginalActualMovingWritebackUniformCount k)):=Fin.ext mode
  have seedEq:(⟨⟨0,by unfold qn texOriginalActualMovingWritebackUniformCount; omega⟩,view.tapeA,view.tapeB,view.headA,view.headB⟩:Configuration qn _ _)=x:=by
    have eta:x=⟨x.state,x.tapeA,x.tapeB,x.headA,x.headB⟩:=by cases x; rfl
    conv_rhs => rw [eta,state0]
    rfl
  rw [seedEq] at result
  obtain ⟨early,hit,visit,ax,bx,em,rem,other,off,g,r,p,a⟩:=result
  refine ⟨early,?_,visit,rfl,ax,bx,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · by_cases h:reverse lane=true
    · exact Or.inr (hit.trans (ite_eq_left h))
    · exact Or.inl (hit.trans (ite_eq_right h))
  · intro j hj i hi t ht
    by_cases eq:j=lane
    · subst j
      exact (em i hi t ht).trans (congrArg
        (fun w=>( (texEpochIncomingSlotDatum hp E w lane).1,false))
        (outside _ (ADataAway i t)))
    · exact (other j eq _).trans (oldEmit j (by
        have ne:j.val≠lane.val:=fun e=>eq (Fin.ext e); omega) i hi t ht)
  · intro j hj i hi
    by_cases eq:j=lane
    · subst j
      exact (rem i hi).trans (pending lane le_rfl _)
    · exact (other j eq _).trans (oldRemain j (by
        have ne:j.val≠lane.val:=fun e=>eq (Fin.ext e); omega) i hi)
  · intro j hj z
    have ne:j≠lane:=by intro eq; subst j; omega
    exact (other j ne z).trans (pending j (by omega) z)
  · intro z hz
    exact (off z (fun d dh eq=>by
      have h:=inside lane d dh
      rcases hz with hL|hR
      · omega
      · omega)).trans (ext z hz)
  · intro z; exact (g z).trans (outer z)
  · intro z; exact (r z).trans (raw z)
  · intro z; exact (p z).trans (prot z)
  · intro z hz; exact (a z hz).trans (outside z hz)

end TwoTapes.Physical.Preparation
