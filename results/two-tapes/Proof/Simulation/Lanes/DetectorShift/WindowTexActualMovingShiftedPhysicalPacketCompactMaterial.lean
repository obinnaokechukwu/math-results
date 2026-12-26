module
public import WindowTexActualMovingCausalPrefixPacketMaterial
public import WindowTexActualMovingSuccessfulShiftRawInletCustodyMaterial
public import WindowTexActualSuccessfulShiftReachesNextChartMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual successful detector+shift, exactly measured on the same
physical return. The clock and Work prefix are recorded once,
together with the actual emitted datum and next centered window. -/
structure TexActualMovingShiftedPhysicalPacketGenericMaterial {q A B k g V:Nat}
    (word:Fin B→Fin k→Fin g×Bool)(datumRead:Fin A→Fin k→Fin g×Bool)
    (navRead:Fin A→Fin V)(shortARead:Fin A→Fin 4)
    (leftRead:Fin B→Bool)(guideRead:Fin B→Fin (k+1)→Bool)(rawGuide:Fin B→Bool)
    (counterLo counterHi counterDigit:Fin B→Bool)(shortBRead:Fin B→Fin 4)
    (mode:Fin q)(Aj W Bc B0 ALo Bp:Int)(m u j:Nat)
    (center:Fin k→Int)(reverse:Fin k→Bool)(used:Fin k→Nat)
    (logicalOut:TexActualVirtualRecordMaterial k g)
    (x:Configuration q A B) where
  fitPaid:Nat
  shiftPaid:Nat
  out:Configuration q A B
  state:out.state=mode
  poseA:out.headA=Aj
  poseB:out.headB=W+Int.ofNat (6*m)
  fitCap:fitPaid≤k*(40*m)
  shiftCap:shiftPaid≤k*((2*(k+10)+82)*m)
  window:∀l i,i≤6*m → let z:=texActualOrientedWindowColumnMaterial (texActualSignedShiftedCenterMaterial center reverse used l) m (reverse l) i
    word (out.tapeB (W+Int.ofNat i)) l=
      (logicalOut.data l z,decide (z=logicalOut.head l))
  emitted:∀l i,i<used l → datumRead (out.tapeA (Aj+Int.ofNat i)) l=
    (logicalOut.data l (texActualSignedWindowColumnMaterial center reverse m i l),true)
  valid:∀l i,i<m → (datumRead (out.tapeA (Aj+Int.ofNat i)) l).2=decide (i<used l)
  nav:∀z,navRead (out.tapeA z)=navRead (x.tapeA z)
  shortA:∀i<m,shortARead (out.tapeA (Aj+Int.ofNat i))=shortARead (x.tapeA (Aj+Int.ofNat i))
  zeroGuide:∀l:Fin k,∀z,W+Int.ofNat (6*m)≤z → z≤Bc-2 → guideRead (out.tapeB z) l.castSucc=false
  saved:∀i≤m+1,leftRead (out.tapeB (W+Int.ofNat (6*m)+Int.ofNat i))=decide (i=m+1)
  right:∀z,W+Int.ofNat (6*m)≤z → z≤Bc-1 → rawGuide (out.tapeB z)=decide (z=Bc-1)
  arith:∀i<u,let w:=out.tapeB (ALo+Int.ofNat i);counterLo w=decide (i=0)∧counterHi w=decide (i+1=u)
  index:texSlotCounterValue u (fun i=>counterDigit (out.tapeB (ALo+Int.ofNat i)))=j
  shortB:∀ i<m,let w:=shortBRead (out.tapeB (B0+Int.ofNat i))
    rulerLowBit w=decide (i=0)∧rulerHighBit w=decide (i+1=m)
  signs:∀l,guideRead (out.tapeB (W+Int.ofNat (8*m+1+l.val))) (Fin.last k)=reverse l
  wall:∀z,W≤z → z≤W+Int.ofNat (8*m) → guideRead (out.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m))
  left:∀z,leftRead (out.tapeB z)=leftRead (x.tapeB z)
  rawHome:∀z,Bp≤z → z≤Bc-2 → rawGuide (out.tapeB z)=decide (z=Bp)
  header:∀z,Bc≤z → out.tapeB z=x.tapeB z

abbrev TexActualMovingShiftedPhysicalPacketCompactMaterial {q a b p h k g:Nat}
    (_ha0:0<a)(hN:0<ConsumedPackedB a)(hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))(hA:0<TexActualDetectorDeepRawA a)
    (h0:0<2*b)(hc:0<TexFixedArithBase b)(hb:0<ConsumedPackedB (TexFixedArithBase b))(hp:0<p)(hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))(hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg:0<h)
    (D:(Fin (k+1) → Bool)≃Fin h)(E:Fin p≃(Fin k → Fin g×Bool))
    (mode:Fin q)(Aj W Bc B0 ALo Bp:Int)(m u _e j _K:Nat)
    (center:Fin k→Int)(reverse:Fin k→Bool)(used:Fin k→Nat)
    (logicalOut:TexActualVirtualRecordMaterial k g)
    (x:Configuration q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) : Type :=
  let gr:=texEpochRecordGuidePos hg
  let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
  TexActualMovingShiftedPhysicalPacketGenericMaterial
    (fun v=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld gr v))
    (texEpochIncomingSlotDatum hp E)
    (texActualMovingStageNavReadMaterial hN hw ha hA hp)
    (texActualDetectorFixedShortRead hp ha hA)
    (texEpochRecordLeftRead hg) (texEpochLaneGuideRead D hg)
    (fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2)))
    F.lo F.hi F.digit
    (fun w=>unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    mode Aj W Bc B0 ALo Bp m u j center reverse used logicalOut x

/-- Actual generic mounted quiet fit+shift cut, separately from
physical raw chart so that finite alphabet reduction is not
repeated in every proof-valued field. -/
structure TexActualMovingShiftedQuietCutMaterial {q A B k g u v:Nat}
    (S:Table q A B)
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord A B) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))) (ctrl:Fin v)
    (ownsA ownsB:Int→Prop) (Aj W:Int)(m K fitPaid shiftPaid:Nat)(x out:Configuration q A B):Prop where
  outEq:out=run S x (fitPaid+shiftPaid)
  work:let wrap (z:Configuration q A B):=texActualNonrootPhysicalWrap (u:=u) z ctrl ordinal coin cursor latch
    ∀t≤fitPaid+shiftPaid,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap x)=
      some (wrap (run S x t),texTwoTapeOriginalQuietReports (run S x) cursor ordinal 0 t)
  visits:∀t≤fitPaid+shiftPaid,ownsA (run S x t).headA∧ownsB (run S x t).headB
  aRect:∀t≤fitPaid+shiftPaid,Aj≤(run S x t).headA∧(run S x t).headA<Aj+Int.ofNat (K*m)∧W≤(run S x t).headB
  aExterior:∀t≤fitPaid+shiftPaid,∀z,z<Aj∨Aj+Int.ofNat (K*m)≤z → (run S x t).tapeA z=x.tapeA z
  bExterior:∀t≤fitPaid+shiftPaid,∀z,z<W → (run S x t).tapeB z=x.tapeB z

end TwoTapes.Physical.Preparation
