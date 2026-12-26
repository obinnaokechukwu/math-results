module
public import WindowTexOriginalActualEmittedRuntimeDecodedFields
public import WindowTexActualEmittedStationaryLaneMirrorHeldMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Whole emitted run's raw control preservation from its actual
measured signed writes and exact exterior. No new run assumption:
the existing runtime theorem provides these two field equations. -/
theorem texActualEmittedRuntimeMirrorFieldsMaterial {p h b r k g:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr:0<r)
    (E:Fin p≃TexOriginalLogicalRecord k g) (lane:Fin k) (dir:Motion)
    (c y:Configuration 8 (2*TexOriginalDirectDonorA p h) (r*TexOriginalSharedFrameB p b))
    (A1:Int) (start n K m:Nat) (counts:Nat→Nat)
    (written:∀ i<n,∀ t<counts i,y.tapeB (signedRulerAddress c.headB dir (texOriginalActualEmittedCount counts i+t))=
      @texOriginalActualEmittedStationaryLanePut p b r k g hp hd hh hr gr E lane
        (@texEpochIncomingSlotDatum p h k g hp E (c.tapeA (A1+Int.ofNat ((start+i)*(K*m))+Int.ofNat t)) lane).1
        (c.tapeB (signedRulerAddress c.headB dir (texOriginalActualEmittedCount counts i+t))))
    (outside:∀ z,(∀ d<texOriginalActualEmittedCount counts n,z≠signedRulerAddress c.headB dir d) → y.tapeB z=c.tapeB z) :
    ∀ z,@texEpochMirrorRawControl p b hp hd hh hr (@stationarySlotOld r (TexOriginalSharedFrameB p b) gr (y.tapeB z))=
      @texEpochMirrorRawControl p b hp hd hh hr (@stationarySlotOld r (TexOriginalSharedFrameB p b) gr (c.tapeB z)) := by
  intro z
  by_cases cell:∃ d<texOriginalActualEmittedCount counts n,z=signedRulerAddress c.headB dir d
  · obtain ⟨d,hd',eq⟩:=cell
    obtain ⟨i,hi,t,ht,loc⟩:=texOriginalActualEmittedCountCover counts n d hd'
    rw [eq,loc,written i hi t ht]
    exact @texActualEmittedStationaryLanePutMirrorHeldMaterial p b r k g hp hd hh hr gr E lane _ _
  · rw [outside z (fun d hd' eq=>cell ⟨d,hd',eq⟩)]

end TwoTapes.Physical.Preparation
