module
public import WindowTexActualMovingLiveHistoryFullReferenceMaterial
public import WindowTexActualMovingEndingHistoryFromMeasuredExteriorMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The ending current flag carries the same actual parent live
history. The measured child has left only its real current A slot,
and the actual returned reauthor/fit/flag preserves prior raw A
outside it and B below W. Current tile navigation and flag are
the genuine authored fields. All earlier retired and stationary
facts for the writeback are derived rather than supplied. -/
theorem texActualMovingEndingFlagHistoryChartMaterial {q a b p h k g:Nat}
    (ha0:0<a) (hp:0<p) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (h0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b)))) (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg:0<h)
    (D:(Fin (k+1) → Bool)≃Fin h) (E:Fin p≃(Fin k → Fin g×Bool)) (filler:Fin g)
    (mode:Fin q) (A1 Bp D0 W Bc B0 ALo:Int) (K L m u e n:Nat)
    (mp:0<m) (Kroom:8≤K) (_width:2^u*m=L) (layout:W=D0+Int.ofNat (4*L)+1)
    (parent logical out:TexActualVirtualRecordMaterial k g) (origin:Fin k → Int)
    (reverse:Fin k → Bool) (used:Fin k → Nat) (trail:Fin k → Int)
    (referenceA:Int → Fin (2*TexSelectedAllocatorFullA p a))
    (referenceB:Int → Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (x flag:Configuration q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (history:TexActualMovingLiveHistoryFullReferenceMaterial ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg D E filler mode
      A1 Bp D0 W Bc B0 ALo K L m u e n parent logical origin reverse used trail referenceA referenceB x)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (cursor:Nat) (rows:List (Fin k → Fin g))
    (actual:texActualVirtualRun source m cursor logical=some (out,rows)):
    let Aj:=A1+Int.ofNat ((1+n)*(K*m))
    let Aobs:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    let low:=fun w=>rulerLowBit (unitRulerBits (Aobs w))
    let home:=texActualRetainedOriginReadMaterial ha0 hN hw ha hA hp
    (∀ z,z<Aj∨Aj+Int.ofNat (K*m)≤z → flag.tapeA z=x.tapeA z) →
    (∀ z,z<W → flag.tapeB z=x.tapeB z) →
    (∀ i<K*m,low (flag.tapeA (Aj+Int.ofNat i))=decide (i=0)∧home (flag.tapeA (Aj+Int.ofNat i))=false) →
    texEpochSlotOneWindowCap (flag.tapeA Aj)=true →
    (∀ z,low (flag.tapeA z)=low (referenceA z)) ∧
    TexActualMovingPostParentLowChartMaterial A1 (2^u) K m low flag ∧
    (∀ i<m,let w:=texActualDetectorFixedShortRead hp ha hA (flag.tapeA (A1+Int.ofNat i))
      rulerLowBit w=decide (i=0)∧rulerHighBit w=decide (i+1=m)) ∧
    (∀ i≤6*m,texEpochSlotOneWindowCap (flag.tapeA (A1+Int.ofNat i))=decide (i=6*m)) ∧
    (∀ i≤n,texEpochSlotOneWindowCap (flag.tapeA (A1+Int.ofNat ((1+i)*(K*m))))=decide (i=n)) ∧
    (∀ i<n,∀t<m,rulerHighBit (texActualDetectorFixedShortRead hp ha hA
      (flag.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)))=decide (t+1=m)) ∧
    (∀z,A1≤z → z<A1+Int.ofNat (K*L) → home (flag.tapeA z)=decide (z=A1)) ∧
    TexActualMovingRetiredPayloadMaterial (texEpochIncomingSlotDatum hp E) A1 K m n origin reverse used out flag.tapeA ∧
    TexActualMovingStationaryOutsideCoveredMaterial
      (fun w l=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) l)
      D0 L m n parent origin reverse used out flag.tapeB ∧
    (∀ z,z<W → flag.tapeB z=referenceB z) ∧
    (∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochRecordLeftRead hg (flag.tapeB z)=decide (z=D0)) ∧
    (∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (flag.tapeB z) (Fin.last k)=decide (z=D0+Int.ofNat (4*L))) ∧
    (∀l:Fin k,∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (flag.tapeB z) l.castSucc=decide (z=trail l)) ∧
    (∀ l,let center:=texActualMovingCenterAtMaterial origin reverse used n
      center l-Int.ofNat (2*m)≤out.head l∧out.head l≤center l+Int.ofNat (2*m)) := by
  intro Aj Aobs low home aExterior bExterior currentNav currentFlag
  obtain ⟨head,inlet⟩:=history.inlet
  have km:m≤K*m:=by
    calc m=1*m:=by simp
         _≤K*m:=Nat.mul_le_mul_right _ (by omega)
  have six:6*m<(1+n)*(K*m):=calc
    _<K*m:=Nat.mul_lt_mul_of_pos_right (by omega) mp
    _≤(1+n)*(K*m):=by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (K*m) (show 1≤1+n by omega)
  have beforeFirst(i:Nat)(hi:i≤6*m):A1+Int.ofNat i<Aj:=
    Int.add_lt_add_left (Int.ofNat_lt.mpr (hi.trans_lt six)) _
  have beforePrior(i:Nat)(hi:i<n)(t:Nat)(ht:t<m):A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t<Aj:=by
    have step:(1+i)*(K*m)+t<(1+i+1)*(K*m):=by
      exact (Nat.add_lt_add_left (ht.trans_le km) ((1+i)*(K*m))).trans_eq (by simp only [Nat.add_mul,Nat.one_mul])
    have bound:(1+i+1)*(K*m)≤(1+n)*(K*m):=Nat.mul_le_mul_right _ (by omega)
    have cast:Int.ofNat ((1+i)*(K*m)+t)<Int.ofNat ((1+n)*(K*m)):=Int.ofNat_lt.mpr (step.trans_le bound)
    change A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t<A1+Int.ofNat ((1+n)*(K*m))
    simpa only [Int.ofNat_eq_natCast,Int.natCast_add,Int.add_assoc] using Int.add_lt_add_left cast A1
  have priorRaw(i:Nat)(hi:i<n)(t:Nat)(ht:t<m):flag.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)=
      x.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t):=aExterior _ (Or.inl (beforePrior i hi t ht))
  have offset(z:Int)(lo:Aj≤z)(hi:z<Aj+Int.ofNat (K*m)):∃ i<K*m,z=Aj+Int.ofNat i:=by
    let t:=(z-Aj).toNat
    have cast:Int.ofNat t=z-Aj:=Int.toNat_of_nonneg (by omega)
    have bound:Int.ofNat t<Int.ofNat (K*m):=calc
      _=z-Aj:=cast
      _<_:=by omega
    exact ⟨t,Int.ofNat_lt.mp bound,by omega⟩
  have navAll(z:Int):low (flag.tapeA z)=low (referenceA z):=by
    by_cases off:z<Aj∨Aj+Int.ofNat (K*m)≤z
    · rw [aExterior z off]
      exact history.navAll z
    · obtain ⟨t,ht,eq⟩:=offset z (by omega) (by omega)
      rw [eq]
      have addr:Aj+Int.ofNat t=A1+Int.ofNat ((1+n)*(K*m)+t):=by
        change A1+Int.ofNat ((1+n)*(K*m))+Int.ofNat t=_
        rw [Int.add_assoc]
        exact congrArg (fun z:Int=>A1+z) (Int.ofNat_add_ofNat _ _)
      exact (currentNav t ht).1.trans (by rw [addr]; exact (history.referenceLow (1+n) history.live t ht).symm)
  have originAll(z:Int)(lo:A1≤z)(hi:z<A1+Int.ofNat (K*L)):home (flag.tapeA z)=decide (z=A1):=by
    by_cases off:z<Aj∨Aj+Int.ofNat (K*m)≤z
    · rw [aExterior z off]
      exact history.home z lo hi
    · obtain ⟨t,ht,eq⟩:=offset z (by omega) (by omega)
      have ne:z≠A1:=by
        have before:A1<Aj:=by simpa using beforeFirst 0 (Nat.zero_le _)
        omega
      rw [decide_eq_false ne,eq]
      exact (currentNav t ht).2
  have fit(l:Fin k):let center:=texActualMovingCenterAtMaterial origin reverse used n
      center l-Int.ofNat m≤logical.head l∧logical.head l≤center l+Int.ofNat m:=by
    intro center
    obtain ⟨lo,hi⟩:=inlet.headBound l
    have coord:=inlet.headValue l
    change texActualOrientedWindowColumnMaterial (center l) m (reverse l) (head l)=logical.head l at coord
    have loZ:Int.ofNat (2*m)≤Int.ofNat (head l):=Int.ofNat_le.mpr lo
    have hiZ:Int.ofNat (head l)≤Int.ofNat (4*m):=Int.ofNat_le.mpr hi
    unfold texActualOrientedWindowColumnMaterial at coord
    cases turn:reverse l <;> simp only [turn,Bool.false_eq_true,ite_false,ite_true,Int.ofNat_eq_natCast,Int.natCast_mul] at coord loZ hiZ ⊢ <;> omega
  have semantic:=texActualMovingEndingHistoryFromMeasuredExteriorMaterial (texEpochIncomingSlotDatum hp E)
    (fun w l=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) l)
    A1 D0 W L K m n parent logical out origin reverse used source cursor rows actual mp (by omega)
    x.tapeA flag.tapeA x.tapeB flag.tapeB history.retired history.outsideStation fit priorRaw bExterior
  refine ⟨navAll,?_,?_,?_,?_,?_,originAll,semantic.1,semantic.2,?_,?_,?_,?_,?_⟩
  · intro i hi t ht
    exact (navAll _).trans (history.referenceLow i hi t ht)
  · intro i hi
    rw [aExterior _ (Or.inl (beforeFirst i (by omega)))]
    exact history.firstShort i hi
  · intro i hi
    rw [aExterior _ (Or.inl (beforeFirst i hi))]
    exact history.firstCap i hi
  · intro i hi
    by_cases eq:i=n
    · subst i
      rw [decide_eq_true rfl]
      exact currentFlag
    · have prior:i<n:=by omega
      rw [decide_eq_false eq]
      have raw:=priorRaw i prior 0 mp
      change flag.tapeA (A1+Int.ofNat ((1+i)*(K*m))+0)=x.tapeA (A1+Int.ofNat ((1+i)*(K*m))+0) at raw
      rw [Int.add_zero] at raw
      rw [raw]
      exact history.retiredFlags i prior
  · intro i hi t ht
    rw [priorRaw i hi t ht]
    exact history.retiredShort i hi t ht
  · intro z lo
    exact (bExterior z lo).trans (history.beforeW z lo)
  · intro z lo hi
    rw [bExterior z (by omega)]
    exact history.stationLeft z lo hi
  · intro z lo hi
    rw [bExterior z (by omega)]
    exact history.stationHigh z lo hi
  · intro l z lo hi
    rw [bExterior z (by omega)]
    exact history.trailChart l z lo hi
  · intro l center
    have bound:=(texActualVirtualRunLengthAndHeadEnvelope source m cursor logical out rows actual).2 l
    have old:=fit l
    change center l-Int.ofNat m≤logical.head l∧logical.head l≤center l+Int.ofNat m at old
    simp only [Int.ofNat_eq_natCast,Int.natCast_mul] at bound old ⊢
    constructor <;> omega

end TwoTapes.Physical.Preparation
