module
public import WindowTexActualSelectedFrameI1RawColumnsMaterial
public import WindowTexActualEpochSelectedColdUnitServiceMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The positive root uses exactly the selected raw count
codec and record view already chosen in the actual cold-unit
service, on the same permanent×guide A and protected master B
carrier. Its I1 is derived from the attained original raw
header and loaded physical columns, not supplied. -/
theorem texActualRootSelectedPositiveFrameInputMaterial {q perm guides base p h k g : Nat}
    (_ha0 : 0<TexActualEpochBaseAMaterial perm guides) (_hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))
    (_hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase (UnitRulerB base)))))
    (E : Fin p≃(Fin k→Fin g×Bool)) (kPos : 0<k)
    (zero entry : Fin q)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (epochStart s K SB : Nat) (positive : 0<s) (D0 : Int)
    (c : Configuration q (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)))
    (logical : TexActualVirtualRecordMaterial k g) (ordinal cursor : Nat)
    (ownsA ownsB writesA writesB : Int→Prop)
    (atMode : c.state=entry) (atA : c.headA=0) (atB : c.headB=D0-Int.ofNat s)
    (header : ∀ i<s,let w:=c.tapeB (D0-Int.ofNat s+Int.ofNat i);
      let head:=unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) w)
      texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg) w=true ∧
      rulerLowBit (texHeaderFlags hd head)=decide (i=0) ∧ rulerHighBit (texHeaderFlags hd head)=decide (i+1=s))
    (columns : ∀ i≤4*2^s,∀ j : Fin k,
      texActualSharedUnitLaneMaterial hp hd hh hr (texEpochRecordGuidePos hg) E (c.tapeB (D0+Int.ofNat i)) j=
        (logical.data j (logical.head j-2*Int.ofNat (2^s)+Int.ofNat i),decide (i=2*2^s)))
    (recordOwn : ∀ i≤4*2^s,ownsB (D0+Int.ofNat i))
    (sourceDate : cursor=epochStart) (clockCredit : cursor≤ordinal+1)
    (available : ∀ i<2^s,∃ cmd,source (cursor+i)=some cmd)
    (grantA : ∀ z,0≤z → z<Int.ofNat (K*2^s) → ownsA z∧writesA z)
    (grantB : ∀ z,D0-Int.ofNat s≤z → z<D0-Int.ofNat s+Int.ofNat (SB*2^s) → ownsB z∧writesB z) :
    let A:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)
    let _gr:=texEpochRecordGuidePos hg
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase (UnitRulerB base))))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let baseCodec:=texPreparedBankCountCodec hA hp hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec baseCodec hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(E d l).1,fun d l=>(E d l).2⟩ : TexStationaryRecordView p k g)
    let high:=fun w : Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart 0 s K SB
      0 (D0-Int.ofNat s) c logical ordinal cursor ownsA ownsB writesA writesB :=by
  intro A gr raw baseCodec U V high token first last
  have mode : c.state=(if s=0 then zero else entry):=atMode.trans (ite_eq_right (Nat.ne_of_gt positive)).symm
  have addr (i : Nat) : D0-Int.ofNat s+Int.ofNat s+Int.ofNat i=D0+Int.ofNat i:=by omega
  have cell (i : Nat) (hi : i<4*2^s+1) (j : Fin k) :
      texActualSelectedRecordColumnMaterial hp hd hr hg E (c.tapeB (D0-Int.ofNat s+Int.ofNat s+Int.ofNat i)) j=
        (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*2^s)),decide (i=2*2^s)) :=by
    rw [addr]
    have f:=columns i (by omega) j
    have eq : logical.head j-2*Int.ofNat (2^s)+Int.ofNat i=logical.head j+Int.ofNat i-Int.ofNat (2*2^s):=by
      rw [show Int.ofNat (2*2^s)=2*Int.ofNat (2^s) from Int.natCast_mul _ _]
      omega
    exact f.trans (congrArg (fun z=>(logical.data j z,decide (i=2*2^s))) eq)
  have date : cursor=epochStart+0*2^s:=by simpa using sourceDate
  exact texActualSelectedFrameInputOfRawColumnsMaterial hA hp hB hp hd hr hg raw E kPos zero entry high
    source epochStart 0 s K SB 0 (D0-Int.ofNat s) c logical ordinal cursor ownsA ownsB writesA writesB
    mode atA atB header (fun hs=>(Nat.ne_of_gt positive hs).elim)
    (fun i hi=>by rw [addr]; exact recordOwn i (by omega)) cell date clockCredit available (fun z lo hi=>grantA z lo (by simpa only [Int.zero_add] using hi)) grantB

end TwoTapes.Physical.Preparation
