module
public import WindowTexActualSelectedAllLanePhysicalTableMaterial
public import WindowTexActualInitialLaneFinalSelectedDataMaterial
public import WindowTexActualInitialLaneFinalAChartMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texActualInitialLaneUsedMaterial (L q : Nat) : Nat :=
  if q<2*L then 2*L-q else q-2*L

def texActualInitialLaneReverseMaterial (L q : Nat) : Bool := decide (q<2*L)

def texActualInitialLaneIncomingStartMaterial (Dp : Int) (N m L q : Nat) : Int :=
  if N=0∨texActualInitialLaneUsedMaterial L q=0 then Dp+Int.ofNat q
  else signedRulerAddress (Dp+Int.ofNat q) (texWindowTemplateBMotion (texActualInitialLaneReverseMaterial L q)) (3*m+1)

def texActualInitialLaneTrailingAtMaterial (Dp : Int) (m L q : Nat) : Int :=
  signedRulerAddress (Dp+Int.ofNat q) (texWindowTemplateBMotion (!texActualInitialLaneReverseMaterial L q)) (3*m)

/-- The actual original fixed logical lane induction invariant.
Physical charts use the literal current selected readers. For
future lanes the actual original D entering and returned marks
survive. For earlier lanes actual incoming strips, signed W record,
trailing guide and sign are retained against the one true original
stationary raw tape. No old temporary mirror assumption for the
last lane; its measured clear is the terminal invariant. -/
structure TexActualInitialLaneInvariantMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (E : Fin p≃TexOriginalLogicalRecord k g) (filler : Fin g)
    (A1 Dp Bc B0 : Int) (K N m L : Nat) (q : Fin k→Nat)
    (beforeB : Int→Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (n : Nat) (x : Configuration (texActualR6OneLaneCountMaterial k) (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize r*TexFixedArithFullB p b)) : Prop where
  entry : x.state=texActualR6LaneEntryMaterial k
  headA : x.headA=A1
  headB : x.headB=Dp
  short : ∀ i<m,let w:=texActualDetectorFixedShortRead hp ha hA (x.tapeA (A1+Int.ofNat i))
    rulerLowBit w=decide (i=0) ∧ rulerHighBit w=decide (i+1=m)
  cap : 0<n → ∀ i≤6*m,texEpochSlotOneWindowCap (x.tapeA (A1+Int.ofNat i))=decide (i=6*m)
  origin : ∀ i≤(N+1)*(K*m),texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (x.tapeA (A1+Int.ofNat i))=decide (i=0)
  firstHigh : ∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (x.tapeA (A1+Int.ofNat i))))=decide (i+1=K*m)
  whole : ∀ j<N,∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
    (x.tapeA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i)))))=decide (i+1=K*m)
  sentinel : ∀ j≤N,stationarySlotPayload (by decide : 0<2)
    (x.tapeA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m))))=(if j=N then (1:Fin 2) else 0)
  stationRaw : ∀ i≤4*L,stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB (Dp+Int.ofNat i))=
    stationarySlotOld (texEpochRecordGuidePos hg) (beforeB (Dp+Int.ofNat i))
  stationLeft : ∀ i≤4*L,texEpochRecordLeftRead hg (x.tapeB (Dp+Int.ofNat i))=decide (i=0)
  stationHigh : 0<n → ∀ i≤4*L,texEpochLaneGuideRead G hg (x.tapeB (Dp+Int.ofNat i)) (Fin.last k)=decide (i=4*L)
  wLeft : ∀ z,Dp+Int.ofNat (4*L+1)≤z → z<Bc-2 → texEpochRecordLeftRead hg (x.tapeB z)=decide (z=Dp+Int.ofNat (4*L+1))
  wHigh : ∀ i≤6*m,texEpochLaneGuideRead G hg (x.tapeB (Dp+Int.ofNat (4*L+1)+Int.ofNat i)) (Fin.last k)=decide (i=6*m)
  mirror : ∀ z,Dp≤z → z≤Bc-2 → texEpochMirrorHighMarker G hg (x.tapeB z)=(if n=k then false else decide (z=Bc-2))
  bShort : ∀ i<m,let w:=texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (x.tapeB (B0+Int.ofNat (m-1-i)))
    rulerHighBit w=decide (i=0) ∧ rulerLowBit w=decide (i+1=m)
  future : ∀ l : Fin k,n≤l.val → ∀ i≤max (2*L) (q l),
    texEpochLaneGuideRead G hg (x.tapeB (Dp+Int.ofNat i)) l.castSucc=decide (i=2*L) ∧
    texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E l (x.tapeB (Dp+Int.ofNat i))=decide (i=q l)
  doneIncoming : ∀ l : Fin k,l.val<n → ∀ j<N,∀ i<m,
    texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E (x.tapeA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i))) l=
      if i<texActualInitialLaneUsedMaterial L (q l) then
        ((texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
          (beforeB (texWindowTemplateBAddress (texActualInitialLaneReverseMaterial L (q l)) (texActualInitialLaneIncomingStartMaterial Dp N m L (q l))
            (j*texActualInitialLaneUsedMaterial L (q l)+i)))) l).1,true)
      else (filler,false)
  doneWindow : ∀ l : Fin k,l.val<n → ∀ i≤6*m,
    texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
      (x.tapeB (Dp+Int.ofNat (4*L+1)+Int.ofNat i))) l=
    texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
      (beforeB (texWindowTemplateBAddress (texActualInitialLaneReverseMaterial L (q l))
        (texActualInitialLaneTrailingAtMaterial Dp m L (q l)) i))) l
  doneCue : ∀ l : Fin k,l.val<n → ∀ i≤4*L,texEpochLaneGuideRead G hg (x.tapeB (Dp+Int.ofNat i)) l.castSucc=
    decide (Dp+Int.ofNat i=texActualInitialLaneTrailingAtMaterial Dp m L (q l))
  doneSign : ∀ l : Fin k,l.val<n → texEpochLaneGuideRead G hg
    (x.tapeB (Dp+Int.ofNat (4*L+1)+Int.ofNat (8*m+1+l.val))) (Fin.last k)=texActualInitialLaneReverseMaterial L (q l)

theorem texActualInitialLaneInvariantInitialMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (E : Fin p≃TexOriginalLogicalRecord k g) (filler : Fin g)
    (A1 Dp Bc B0 : Int) (K N m L : Nat) (q : Fin k→Nat) (kp : 0<k)
    (x : Configuration (texActualR6OneLaneCountMaterial k) (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (entry : x.state=texActualR6LaneEntryMaterial k) (headA : x.headA=A1) (headB : x.headB=Dp)
    (short : ∀ i<m,let w:=texActualDetectorFixedShortRead hp ha hA (x.tapeA (A1+Int.ofNat i))
      rulerLowBit w=decide (i=0) ∧ rulerHighBit w=decide (i+1=m))
    (origin : ∀ i≤(N+1)*(K*m),texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
      (x.tapeA (A1+Int.ofNat i))=decide (i=0))
    (firstHigh : ∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (x.tapeA (A1+Int.ofNat i))))=decide (i+1=K*m))
    (whole : ∀ j<N,∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (x.tapeA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i)))))=decide (i+1=K*m))
    (sentinel : ∀ j≤N,stationarySlotPayload (by decide : 0<2)
      (x.tapeA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m))))=(if j=N then (1:Fin 2) else 0))
    (stationLeft : ∀ i≤4*L,texEpochRecordLeftRead hg (x.tapeB (Dp+Int.ofNat i))=decide (i=0))
    (wLeft : ∀ z,Dp+Int.ofNat (4*L+1)≤z → z<Bc-2 → texEpochRecordLeftRead hg (x.tapeB z)=decide (z=Dp+Int.ofNat (4*L+1)))
    (wHigh : ∀ i≤6*m,texEpochLaneGuideRead G hg (x.tapeB (Dp+Int.ofNat (4*L+1)+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (mirror : ∀ z,Dp≤z → z≤Bc-2 → texEpochMirrorHighMarker G hg (x.tapeB z)=decide (z=Bc-2))
    (bShort : ∀ i<m,let w:=texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (x.tapeB (B0+Int.ofNat (m-1-i)))
      rulerHighBit w=decide (i=0) ∧ rulerLowBit w=decide (i+1=m))
    (future : ∀ l : Fin k,∀ i≤max (2*L) (q l),
      texEpochLaneGuideRead G hg (x.tapeB (Dp+Int.ofNat i)) l.castSucc=decide (i=2*L) ∧
      texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E l (x.tapeB (Dp+Int.ofNat i))=decide (i=q l)) :
    TexActualInitialLaneInvariantMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E filler A1 Dp Bc B0 K N m L q x.tapeB 0 x := by
  refine ⟨entry,headA,headB,short,?_,origin,firstHigh,whole,sentinel,fun _ _=>rfl,stationLeft,?_,
    wLeft,wHigh,?_,bShort,fun l _=>future l,?_,?_,?_,?_⟩
  · intro bad
    omega
  · intro bad
    omega
  · intro z lo hi
    rw [ite_eq_right (by omega : 0≠k)]
    exact mirror z lo hi
  · intro l bad
    omega
  · intro l bad
    omega
  · intro l bad
    omega
  · intro l bad
    omega

end TwoTapes.Physical.Preparation
