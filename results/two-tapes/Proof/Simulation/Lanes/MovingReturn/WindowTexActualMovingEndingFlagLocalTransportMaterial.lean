module
public import WindowTexActualMovingCausalPrefixPacketMaterial
public import WindowTexCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw
public import WindowTexActualMovingReturnedFitPhysicalCustodyMaterial
public import WindowTexActualMovingStageObserversMaterial
public import WindowTexActualMovingOrientedChildCaptureMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact actual achieved detector → retire/flag or true-last flag
custody. The tested tape on the last path is the identity returned
image, whereas the failed path uses the real detector's preserved
raw W and all-lane inclusive wall-zero receipt. In both cases the
countdown inlet charts follow from that same returned slot. -/
theorem texActualMovingEndingFlagLocalTransportMaterial {q a b p h k g:Nat}
    (ha0:0<a)(hN:0<ConsumedPackedB a)(hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))(hA:0<TexActualDetectorDeepRawA a)
    (h0:0<2*b)(hc:0<TexFixedArithBase b)(hb:0<ConsumedPackedB (TexFixedArithBase b))(hp:0<p)(hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))(hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg:0<h)
    (D:(Fin (k+1) → Bool)≃Fin h)(E:Fin p≃(Fin k → Fin g×Bool))(blank:Fin g)
    (mode:Fin q)(ordinary:Bool)(Aj Bp W Bc B0 ALo:Int)(m u e j K paid:Nat)
    (center:Fin k → Int)(reverse:Fin k → Bool)(used:Fin k → Nat)
    (logicalOut:TexActualVirtualRecordMaterial k g)
    (x resumed out tested flag:Configuration q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (stage:TexActualMovingReturnedPhysicalStageMaterial ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg D E blank mode ordinary
      Aj W Bc B0 ALo m u e j K paid center reverse used logicalOut x resumed out)
    (mp:0<m) (Kp:0<K) (high:ALo+Int.ofNat (u-1)=Bc-2)
    (signRoom:∀ l:Fin k,W+Int.ofNat (8*m+1+l.val)≤Bc-1)
    (fitKeepA:∀ z,texEpochIncomingSlotProtected hp (tested.tapeA z)=texEpochIncomingSlotProtected hp (out.tapeA z))
    (fitOutsideA:∀ z,z<Aj∨Aj+Int.ofNat (K*m)≤z → tested.tapeA z=out.tapeA z)
    (fitRawB:∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (tested.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB z))
    (fitLeft:∀ z,texEpochRecordLeftRead hg (tested.tapeB z)=texEpochRecordLeftRead hg (out.tapeB z))
    (fitWall:∀ z,texEpochLaneGuideRead D hg (tested.tapeB z) (Fin.last k)=texEpochLaneGuideRead D hg (out.tapeB z) (Fin.last k))
    (fitOutsideB:∀ z,z<W∨W+Int.ofNat (6*m)<z → tested.tapeB z=out.tapeB z)
    (fitWallZero:∀ l:Fin k,texEpochLaneGuideRead D hg (tested.tapeB (W+Int.ofNat (6*m))) l.castSucc=false)
    (flagOldA:∀ z,stationarySlotOld (by decide:0<2) (flag.tapeA z)=stationarySlotOld (by decide:0<2) (tested.tapeA z))
    (flagOutsideA:∀ z,z≠Aj → flag.tapeA z=tested.tapeA z)
    (flagOldB:∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (flag.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (tested.tapeB z))
    (flagGuideB:∀ z l,texEpochLaneGuideRead D hg (flag.tapeB z) l=texEpochLaneGuideRead D hg (tested.tapeB z) l)
    (flagOutsideB:∀ z,z≠W+Int.ofNat (7*m+1) → flag.tapeB z=tested.tapeB z)
    (flagClear:ordinary=true → texEpochRecordLeftRead hg (flag.tapeB (W+Int.ofNat (7*m+1)))=false)
    (flagLastEcho:ordinary=false → flag.tapeB=tested.tapeB)
    (rawHome:∀z,Bp≤z → z≤Bc-2 → decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (out.tapeB z)=(1:Fin 2))=decide (z=Bp))
    (leftOrdinary:∀z,W≤z → z≤Bc-2 → z≠W+Int.ofNat (7*m+1) → texEpochRecordLeftRead hg (out.tapeB z)=decide (z=W))
    (leftLast:ordinary=false → ∀z,W≤z → z≤Bc-2 → texEpochRecordLeftRead hg (out.tapeB z)=decide (z=W)):
    let gr:=texEpochRecordGuidePos hg
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    (∀ z,z<Aj∨Aj+Int.ofNat (K*m)≤z → flag.tapeA z=out.tapeA z) ∧
    (∀ i<K*m,rulerLowBit (unitRulerBits (nav (flag.tapeA (Aj+Int.ofNat i))))=decide (i=0)∧
      texActualRetainedOriginReadMaterial ha0 hN hw ha hA hp (flag.tapeA (Aj+Int.ofNat i))=false) ∧
    (∀ z,z<W → flag.tapeB z=out.tapeB z) ∧
    (∀ z,W≤z → z≤Bc-2 → texEpochRecordLeftRead hg (flag.tapeB z)=decide (z=W)) ∧
    (∀ l,texEpochLaneGuideRead D hg (flag.tapeB (W+Int.ofNat (8*m+1+l.val))) (Fin.last k)=reverse l) ∧
    (∀ i≤6*m,texEpochLaneGuideRead D hg (flag.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m)) ∧
    (∀ z,W≤z → z≤Bc-1 → decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (flag.tapeB z)=(1:Fin 2))=decide (z=Bc-1)) ∧
    (∀ z,Bp≤z → z≤Bc-2 → decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (flag.tapeB z)=(1:Fin 2))=decide (z=Bp)) ∧
    (∀ i<u,let w:=flag.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) ∧
    texSlotCounterValue u (fun i=>F.digit (flag.tapeB (ALo+Int.ofNat i)))=j ∧
    (∀ l:Fin k,∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-2 → texEpochLaneGuideRead D hg (flag.tapeB z) l.castSucc=false) ∧
    (∀ l i,i≤6*m → texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr (flag.tapeB (W+Int.ofNat i))) l=
      (logicalOut.data l (texActualOrientedWindowColumnMaterial (center l) m (reverse l) i),
        decide (texActualOrientedWindowColumnMaterial (center l) m (reverse l) i=logicalOut.head l))) ∧
    (∀ z,stationarySlotOld gr (flag.tapeB z)=stationarySlotOld gr (out.tapeB z)) := by
  intro gr F nav
  let H:=W+Int.ofNat (6*m)
  let saved:=W+Int.ofNat (7*m+1)
  have oldB(z:Int):stationarySlotOld gr (flag.tapeB z)=stationarySlotOld gr (out.tapeB z):=(flagOldB z).trans (fitRawB z)
  have navHeld(z:Int):nav (flag.tapeA z)=nav (out.tapeA z):=by
    have first:nav (flag.tapeA z)=nav (tested.tapeA z):=by
      unfold nav texActualMovingStageNavReadMaterial
      rw [flagOldA z]
    exact first.trans (texActualMovingStageObserversHeldMaterial hN hw ha hA hp _ _ (fitKeepA z)).2.1
  have savedAfter:W<saved:=by
    dsimp only [saved]
    have pos:Int.ofNat 0<Int.ofNat (7*m+1):=Int.ofNat_lt.mpr (Nat.zero_lt_succ _)
    change (0:Int)<Int.ofNat (7*m+1) at pos
    omega
  have hBelow:W≤H:=Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
  have observed(z:Int)(hi:z<Bc):=texCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw hg h0 hc hb hp hB hd hh hr
      (flag.tapeB z) (resumed.tapeB z) ((congrArg (texEpochMirrorRawControl hp hd hh hr) (oldB z)).trans (stage.rawHeld z hi))
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,oldB⟩
  · intro z off
    have ne:z≠Aj:=by
      rcases off with lo|hi
      · exact ne_of_lt lo
      · intro eq
        rw [eq] at hi
        have strict:0<Int.ofNat (K*m):=by
          -- this exact case is the single slot start; the exterior excludes it when width is positive.
          exact Int.ofNat_lt.mpr (Nat.mul_pos Kp mp)
        omega
    exact (flagOutsideA z ne).trans (fitOutsideA z off)
  · intro i hi
    have held:=navHeld (Aj+Int.ofNat i)
    exact ⟨(congrArg (fun w=>rulerLowBit (unitRulerBits w)) held).trans (stage.nav i hi).1,
      (congrArg (texSelectedAllocatorRawOrigin ha0) held).trans (stage.nav i hi).2.2.1⟩
  · intro z lo
    exact (flagOutsideB z (ne_of_lt (lo.trans savedAfter))).trans (fitOutsideB z (Or.inl lo))
  · intro z lo hi
    by_cases ordinaryTrue:ordinary=true
    · by_cases hit:z=saved
      · subst z
        exact (flagClear ordinaryTrue).trans (decide_eq_false (ne_of_gt savedAfter)).symm
      · rw [flagOutsideB z hit,fitLeft z]
        exact leftOrdinary z lo hi hit
    · have ordinaryFalse:ordinary=false:=by
        cases h:ordinary
        · rfl
        · exact False.elim (ordinaryTrue h)
      rw [flagLastEcho ordinaryFalse,fitLeft z]
      exact leftLast ordinaryFalse z lo hi
  · intro l
    let z:=W+Int.ofNat (8*m+1+l.val)
    have beyond:H<z:=by
      dsimp only [H,z]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul]
      omega
    have hi:z<Bc:=by
      have bound:=signRoom l
      change z≤Bc-1 at bound
      omega
    exact (flagGuideB z (Fin.last k)).trans
      ((congrArg (fun w=>texEpochLaneGuideRead D hg w (Fin.last k)) (fitOutsideB z (Or.inr beyond))).trans
        ((congrArg (fun w=>texEpochLaneGuideRead D hg w (Fin.last k)) (stage.off z ⟨hi,Or.inr beyond⟩)).trans (stage.resumeSigns l)))
  · intro i hi
    exact (flagGuideB _ _).trans ((fitWall _).trans (stage.wall i hi))
  · intro z lo hi
    exact (congrArg (fun v:Fin 2=>decide (v=(1:Fin 2))) (observed z (by omega)).2.2.2).trans (stage.resumeRight z lo hi)
  · intro z lo hi
    have fact:=texCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw hg h0 hc hb hp hB hd hh hr
      (flag.tapeB z) (out.tapeB z) (congrArg (texEpochMirrorRawControl hp hd hh hr) (oldB z))
    exact (congrArg (fun v:Fin 2=>decide (v=(1:Fin 2))) fact.2.2.2).trans (rawHome z lo hi)
  · intro i hi
    have less:Int.ofNat i≤Int.ofNat (u-1):=Int.ofNat_le.mpr (by omega)
    have h:ALo+Int.ofNat i<Bc:=by omega
    have obs:=observed _ h
    exact ⟨obs.2.1.trans (stage.resumeArith i hi).1,obs.2.2.1.trans (stage.resumeArith i hi).2⟩
  · have same:∀ i:Fin u,F.digit (flag.tapeB (ALo+Int.ofNat i.val))=F.digit (resumed.tapeB (ALo+Int.ofNat i.val)):=by
      intro i
      have less:Int.ofNat i.val≤Int.ofNat (u-1):=Int.ofNat_le.mpr (by omega)
      exact (observed _ (by omega)).1
    exact (texSlotCounterValueCongr u (fun i=>F.digit (flag.tapeB (ALo+Int.ofNat i))) (fun i=>F.digit (resumed.tapeB (ALo+Int.ofNat i)))
      (fun i hi=>same ⟨i,hi⟩)).trans stage.resumeIndex
  · intro l z lo hi
    rw [flagGuideB]
    by_cases same:z=H
    · subst z; exact fitWallZero l
    · rw [fitOutsideB z (Or.inr (by omega))]
      have nonnegE:0≤Int.ofNat e:=Int.natCast_nonneg _
      have nonnegM:0≤Int.ofNat (4*m):=Int.natCast_nonneg _
      exact stage.zeroCues l z (hBelow.trans lo) (by omega)
  · intro l i hi
    rw [oldB]
    exact stage.returnedWindow l i hi

end TwoTapes.Physical.Preparation
