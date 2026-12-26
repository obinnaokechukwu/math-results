module
public import WindowUnaryStationarySlotPayloadCodec
public import WindowTexChildHeaderPackedClassifier
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

abbrev TexOriginalDirectEndpointA (a : Nat) := 2*a

def texOriginalDirectEndpointOld {a : Nat} (w : Fin (TexOriginalDirectEndpointA a)) : Fin a :=
  stationarySlotOld (by decide : 0<2) w

def texOriginalDirectEndpointBit {a : Nat} (w : Fin (TexOriginalDirectEndpointA a)) : Fin 2 :=
  stationarySlotPayload (by decide : 0<2) w


abbrev TexOriginalDirectDonorA (p h : Nat) :=
  TexOriginalDirectEndpointA (2*(p*TexChildHeaderAlphabet h))


def texEpochActualSlotSplit {p b : Nat} (hp : 0<p) :
    Fin (p*b) ≃ (Fin b × Fin p) where
  toFun w := (stationarySlotOld hp w,stationarySlotPayload hp w)
  invFun z := stationarySlotWord z.2 z.1
  left_inv := by
    intro w
    apply Fin.ext
    change (w.val/p)*p+w.val%p=w.val
    rw [Nat.mul_comm _ p,Nat.add_comm,Nat.mod_add_div]
  right_inv := by
    intro z
    exact Prod.ext (stationarySlotOld_word hp z.2 z.1) (stationarySlotPayload_word hp z.2 z.1)


abbrev TexOriginalLogicalRecord (k g : Nat) := Fin k → Fin g × Bool


def texOriginalWriteRetainedTrack {p k g : Nat} (E : Fin p ≃ TexOriginalLogicalRecord k g)
    (i : Fin k) (fresh : Fin g × Bool) (old : Fin p) : Fin p :=
  E.symm (fun j => if j=i then fresh else E old j)

theorem texOriginalWriteRetainedTrackFields {p k g : Nat} (E : Fin p ≃ TexOriginalLogicalRecord k g)
    (i j : Fin k) (fresh : Fin g × Bool) (old : Fin p) :
    E (texOriginalWriteRetainedTrack E i fresh old) j=
      (if j=i then fresh else E old j) := by
  unfold texOriginalWriteRetainedTrack
  rw [E.apply_symm_apply]

end TwoTapes.Physical.Preparation
