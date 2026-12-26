module
public import WindowTexActualMovingLiveHistoryFullReferenceMaterial
public import WindowTexActualMovingFutureIncomingAfterMeasuredSuccessMaterial
public import WindowTexActualMovingRetiredPayloadCausalMaterial
public import WindowTexActualMovingStationaryOutsideCoveredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Transport of the entire live history along the one measured
successful child, actual emission and fresh next ready. The next inlet
is the genuine measured physical result; only past-strip and
stationary logical invariants are derived here. No future trace is
computed or supplied. -/
theorem texActualMovingLiveHistoryAfterMeasuredSuccessMaterial {q a b p h k g:Nat}
    (ha0:0<a) (hp:0<p) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (h0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b)))) (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg:0<h)
    (D:(Fin (k+1) → Bool)≃Fin h) (E:Fin p≃(Fin k → Fin g×Bool)) (filler:Fin g)
    (mode nextMode:Fin q) (A1 Bp D0 W Bc B0 ALo:Int) (K L m u e n:Nat)
    (parent logical logicalOut:TexActualVirtualRecordMaterial k g) (origin:Fin k → Int)
    (reverse:Fin k → Bool) (used:Fin k → Nat) (trail:Fin k → Int)
    (referenceA:Int → Fin (2*TexSelectedAllocatorFullA p a))
    (referenceB:Int → Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (x y:Configuration q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (prior:TexActualMovingLiveHistoryFullReferenceMaterial ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg D E filler
      mode A1 Bp D0 W Bc B0 ALo K L m u e n parent logical origin reverse used trail referenceA referenceB x)
    (more:1+(n+1)<2^u) (mp:0<m) (Kp:8≤K)
    (layout:W=D0+Int.ofNat (4*L+1))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (cursor:Nat) (rows:List (Fin k → Fin g))
    (actual:texActualVirtualRun source m cursor logical=some (logicalOut,rows))
    (fit:∀l,let center:=texActualMovingCenterAtMaterial origin reverse used n
      center l-Int.ofNat m≤logical.head l∧logical.head l≤center l+Int.ofNat m)
    (inlet:∃ head:Fin k → Nat,
      TexActualMovingPhysicalInputMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg D E nextMode (decide (1+(n+1)+1<2^u))
        (A1+Int.ofNat ((1+(n+1))*(K*m))) W Bc B0 ALo m u e (1+(n+1)) logicalOut head used
        (texActualMovingCenterAtMaterial origin reverse used (n+1)) reverse y)
    (emitted:∀l i,i<used l → texEpochIncomingSlotDatum hp E (y.tapeA (A1+Int.ofNat ((1+n)*(K*m))+Int.ofNat i)) l=
      (logicalOut.data l (texActualSignedWindowColumnMaterial (texActualMovingCenterAtMaterial origin reverse used n) reverse m i l),true))
    (valid:∀l i,i<m → (texEpochIncomingSlotDatum hp E (y.tapeA (A1+Int.ofNat ((1+n)*(K*m))+Int.ofNat i)) l).2=decide (i<used l))
    (datumFuture:∀ d,1+(n+1)+d+1<2^u → ∀l i,i<m → texEpochIncomingSlotDatum hp E (y.tapeA (A1+Int.ofNat ((1+(n+1)+d)*(K*m))+Int.ofNat i)) l=
      texEpochIncomingSlotDatum hp E (x.tapeA (A1+Int.ofNat ((1+(n+1)+d)*(K*m))+Int.ofNat i)) l)
    (aOff:∀ z,z<A1+Int.ofNat ((1+n)*(K*m))∨A1+Int.ofNat ((1+(n+1))*(K*m))+Int.ofNat (K*m)≤z → y.tapeA z=x.tapeA z)
    (nextLow:∀ z,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (y.tapeA z)))=
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (referenceA z))))
    (nextHome:∀ z,A1≤z → z<A1+Int.ofNat (K*L) → texActualRetainedOriginReadMaterial ha0 hN hw ha hA hp (y.tapeA z)=decide (z=A1))
    (retiredFlag:texEpochSlotOneWindowCap (y.tapeA (A1+Int.ofNat ((1+n)*(K*m))))=false)
    (retiredShort:∀ i<m,rulerHighBit (texActualDetectorFixedShortRead hp ha hA (y.tapeA (A1+Int.ofNat ((1+n)*(K*m))+Int.ofNat i)))=decide (i+1=m))
    (heldB:∀ z,z<W → y.tapeB z=x.tapeB z)
    (nextLeft:∀ z,W≤z → z≤Bc-2 → texEpochRecordLeftRead hg (y.tapeB z)=decide (z=W))
    (nextRawHome:∀ z,Bp≤z → z≤Bc-2 → decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (y.tapeB z)=(1:Fin 2))=decide (z=Bp))
    (nextZero:∀ l:Fin k,∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-2 → texEpochLaneGuideRead D hg (y.tapeB z) l.castSucc=false):
    TexActualMovingLiveHistoryFullReferenceMaterial ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg D E filler
      nextMode A1 Bp D0 W Bc B0 ALo K L m u e (n+1) parent logicalOut origin reverse used trail referenceA referenceB y :=by
  have six:6*m<K*m:=Nat.mul_lt_mul_of_pos_right (by omega) mp
  let Aj:=A1+Int.ofNat ((1+n)*(K*m))
  let AjNext:=A1+Int.ofNat ((1+(n+1))*(K*m))
  have firstOff (i:Nat)(hi:i≤6*m):A1+Int.ofNat i<Aj:=by
    have big:K*m≤(1+n)*(K*m):=by simpa only [Nat.one_mul] using (Nat.mul_le_mul_right (K*m) (show 1≤1+n by omega))
    have cmp:i<(1+n)*(K*m):=hi.trans_lt (six.trans_le big)
    exact Int.add_lt_add_left (Int.ofNat_lt.mpr cmp) A1
  have priorOff (i:Nat)(hi:i<n)(t:Nat)(ht:t<m):A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t<Aj:=by
    have delta:(1+i+1)*(K*m)≤(1+n)*(K*m):=Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,Nat.one_mul] at delta
    have lt:(1+i)*(K*m)+t<(1+n)*(K*m):=by omega
    have cast:Int.ofNat ((1+i)*(K*m)+t)=Int.ofNat ((1+i)*(K*m))+Int.ofNat t:=(Int.ofNat_add_ofNat _ _).symm
    have raw:Int.ofNat ((1+i)*(K*m)+t)<Int.ofNat ((1+n)*(K*m)):=Int.ofNat_lt.mpr lt
    rw [cast] at raw
    dsimp only [Aj]
    omega
  have futureOff (i:Nat)(hi:1+(n+1)<i)(t:Nat):AjNext+Int.ofNat (K*m)≤A1+Int.ofNat (i*(K*m))+Int.ofNat t:=by
    have delta:(1+(n+1)+1)*(K*m)≤i*(K*m):=Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,Nat.one_mul] at delta
    have cast:Int.ofNat ((1+(n+1))*(K*m)+K*m)=Int.ofNat ((1+(n+1))*(K*m))+Int.ofNat (K*m):=(Int.ofNat_add_ofNat _ _).symm
    have raw:Int.ofNat ((1+(n+1))*(K*m)+K*m)≤Int.ofNat (i*(K*m)):=Int.ofNat_le.mpr delta
    rw [cast] at raw
    have nonneg:0≤Int.ofNat t:=Int.ofNat_le.mpr (Nat.zero_le _)
    dsimp only [AjNext]
    omega
  have atStation (i:Nat)(hi:i≤4*L):D0+Int.ofNat i<W:=by
    rw [layout]
    exact Int.add_lt_add_left (Int.ofNat_lt.mpr (by omega)) _
  have retired:=texActualMovingRetiredPayloadAfterMeasuredSuccessMaterial (texEpochIncomingSlotDatum hp E)
    A1 K m n origin reverse used source cursor logical logicalOut rows actual mp x.tapeA y.tapeA prior.retired fit
    (fun i hi l t ht=>congrArg (fun w=>texEpochIncomingSlotDatum hp E w l) (aOff _ (Or.inl (priorOff i hi t ht)))) emitted valid
  have nextFuture:=texActualMovingFutureIncomingAfterMeasuredSuccessMaterial hp E A1 K m (2^u) (1+n)
    (texActualMovingCenterAtMaterial origin reverse used n) reverse used filler logical logicalOut source cursor rows actual fit x.tapeA y.tapeA prior.future
    (by intro d hd l i hi; exact datumFuture d hd l i hi)
  rw [texActualMovingCenterAtSuccMaterial] at nextFuture
  have station:=texActualMovingStationaryOutsideCoveredCarryMaterial
    (fun w l=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) l)
    D0 L m n 1 parent logical logicalOut origin reverse used source cursor rows actual x.tapeB y.tapeB prior.outsideStation fit
    (fun i hi l=>congrArg (fun w=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) l) (heldB _ (atStation i hi)))
  refine ⟨more,inlet,retired,nextFuture,station,prior.referenceLow,nextLow,?_,?_,nextHome,?_,?_,?_,?_,?_,?_,?_,prior.trailCoord,nextLeft,nextRawHome,nextZero⟩
  · intro i hi
    rw [aOff _ (Or.inl (firstOff i (by omega)))]
    exact prior.firstShort i hi
  · intro i hi
    rw [aOff _ (Or.inl (firstOff i hi))]
    exact prior.firstCap i hi
  · intro i hi
    by_cases h:i<n
    · have off:=priorOff i h 0 mp
      have off':A1+Int.ofNat ((1+i)*(K*m))<Aj:=by simpa using off
      rw [aOff _ (Or.inl off')]
      exact prior.retiredFlags i h
    · have eq:i=n:=by omega
      subst i
      exact retiredFlag
  · intro i hi t ht
    by_cases h:i<n
    · rw [aOff _ (Or.inl (priorOff i h t ht))]
      exact prior.retiredShort i h t ht
    · have eq:i=n:=by omega
      subst i
      exact retiredShort t ht
  · intro i hi lower t ht
    have addr:A1+Int.ofNat (i*(K*m)+t)=A1+Int.ofNat (i*(K*m))+Int.ofNat t:=by rw [show Int.ofNat (i*(K*m)+t)=Int.ofNat (i*(K*m))+Int.ofNat t from (Int.ofNat_add_ofNat _ _).symm,Int.add_assoc]
    rw [addr,aOff _ (Or.inr (futureOff i lower t)),←addr]
    exact prior.nextShort i hi (by omega) t ht
  · intro z hz
    exact (heldB z hz).trans (prior.beforeW z hz)
  · intro z lo hi
    have off:z<W:=by rw [layout]; have cmp:D0+Int.ofNat (4*L)<D0+Int.ofNat (4*L+1):=Int.add_lt_add_left (Int.ofNat_lt.mpr (by omega)) _; exact hi.trans_lt cmp
    rw [heldB z off]
    exact prior.stationLeft z lo hi
  · intro z lo hi
    have off:z<W:=by rw [layout]; have cmp:D0+Int.ofNat (4*L)<D0+Int.ofNat (4*L+1):=Int.add_lt_add_left (Int.ofNat_lt.mpr (by omega)) _; exact hi.trans_lt cmp
    rw [heldB z off]
    exact prior.stationHigh z lo hi
  · intro l z lo hi
    have off:z<W:=by rw [layout]; have cmp:D0+Int.ofNat (4*L)<D0+Int.ofNat (4*L+1):=Int.add_lt_add_left (Int.ofNat_lt.mpr (by omega)) _; exact hi.trans_lt cmp
    rw [heldB z off]
    exact prior.trailChart l z lo hi

end TwoTapes.Physical.Preparation
