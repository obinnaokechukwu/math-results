module
public import WindowTexActualMeasuredCumulativeVirtualPrefixSlotsMaterial
public import WindowTexActualDetectorFailureNodeGapFromSourceRuns
public import WindowTexActualMovingHeadTubeFromPhysicalIndexMaterial
public import WindowTexActualMovingRetiredPayloadCausalMaterial
public import WindowTexActualStrictChildSourceIntervalMaterial
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- A failed detector on the real current child supplies the logical
outside observation. Segment the actual cumulative virtual trace,
not a hypothetical physical path, into the original slot dates
and apply the already verified source-motion energy gap theorem. -/
theorem texActualMovingFailedGapFromMeasuredLiveDetectorMaterial {k g:Nat}
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (epochStart s row j parentCursor:Nat)(positive:0<s)(jPos:0<j)(notLast:j+1<arity s)
    (parent first current out:TexActualVirtualRecordMaterial k g)
    (reverse:Fin k→Bool)(used head:Fin k→Nat)
    (firstRows priorRows currentRows:List (Fin k→Fin g))
    (parentDate:parentCursor=epochStart+row*2^s):
    let m:=2^texShortExponent s
    let center:=texActualMovingCenterAtMaterial first.head reverse used (j-1)
    texActualVirtualRun source m parentCursor parent=some (first,firstRows) →
    texActualVirtualRun source (j*m) parentCursor parent=some (current,priorRows) →
    texActualVirtualRun source m (parentCursor+j*m) current=some (out,currentRows) →
    (∀l,(if reverse l then -Int.ofNat (used l) else Int.ofNat (used l))=first.head l-parent.head l) →
    texOriginalActualFitPrefixFailed m used head k=true →
    (∀l,(2*m+used l≤head l∧head l≤4*m+used l)↔
      (texActualSignedShiftedCenterMaterial center reverse used l-Int.ofNat m≤out.head l∧
       out.head l≤texActualSignedShiftedCenterMaterial center reverse used l+Int.ofNat m)) →
    TexOriginalPhysicalNodeGap source epochStart s row:=by
  intro m center firstActual priorActual currentActual signed failed criterion
  obtain ⟨states,zeroEq,firstEq,currentEq,outEq,runs⟩:=
    texActualMeasuredCumulativeVirtualPrefixSlotsMaterial source parentCursor m j jPos
      parent first current out firstRows priorRows currentRows firstActual priorActual currentActual
  have scale:texShortExponent s=s-decrement s:=(texActualPhysicalShortScaleMatchesScheduleMaterial s).2.1
  have exactDate(i:Nat):parentCursor+i*m=epochStart+(row*arity s+i)*m:=by
    change parentCursor+i*2^texShortExponent s=epochStart+(row*arity s+i)*2^texShortExponent s
    rw [scale,parentDate]
    exact (texActualStrictChildScaleAndDateMaterial s row i epochStart positive).2.2.2.symm
  have actual (i:Nat)(hi:i<j+1):∃ rows,texActualVirtualRun source m (epochStart+(row*arity s+i)*m) (states i) = some (states (i+1),rows):=by
    rw [←exactDate]
    exact runs i hi
  have signedFirst(l:Fin k):(if reverse l then -Int.ofNat (used l) else Int.ofNat (used l))=(states 1).head l-(states 0).head l:=by
    rw [firstEq,zeroEq]; exact signed l
  have predicted(l:Fin k):center l=(states 1).head l+Int.ofNat (j-1)*((states 1).head l-(states 0).head l):=by
    rw [←signedFirst,firstEq]
    unfold center texActualMovingCenterAtMaterial texActualSignedShiftedCenterMaterial
    by_cases rev:reverse l=true
    · simp only [rev,ite_true,Int.ofNat_eq_natCast,Int.natCast_mul]
      ring
    · have f:reverse l=false:=Bool.eq_false_of_not_eq_true rev
      simp only [f,ite_eq_right (by decide:(false:Bool)≠true),Int.ofNat_eq_natCast,Int.natCast_mul]
  obtain ⟨l,_,bad⟩:=(texOriginalActualFitPrefixFailedRead m used head k).mp failed
  have outside:∃l:Fin k,¬(texActualSignedShiftedCenterMaterial center reverse used l-Int.ofNat m≤(states (j+1)).head l∧
      (states (j+1)).head l≤texActualSignedShiftedCenterMaterial center reverse used l+Int.ofNat m):=by
    exact ⟨l,by rw [outEq]; exact fun h=>bad ((criterion l).mpr h)⟩
  have gap:=texActualDetectorFailureNodeGapFromSourceRuns source epochStart s row states center reverse used j (by omega) notLast
  have mEq:m=(2:Nat)^(s-decrement s):=by dsimp only [m]; rw [scale]
  rw [←mEq] at gap
  exact gap actual signedFirst predicted outside

end TwoTapes.Physical.Preparation
