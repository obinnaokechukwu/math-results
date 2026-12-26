module
public import WindowGeneralOrientedCopyCore

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The low digit is the disposable payload; the entire old A symbol,
including every independently written ruler and guide, is the high digit. -/
def stationarySlotWord {p h : Nat} (payload : Fin p) (old : Fin h) : Fin (p*h) :=
  ⟨old.val*p+payload.val, by
    have cell : old.val*p+payload.val < old.val*p+p :=
      Nat.add_lt_add_left payload.isLt _
    have next : (old.val+1)*p≤h*p := Nat.mul_le_mul_right p (Nat.succ_le_of_lt old.isLt)
    rw [Nat.add_mul,Nat.one_mul] at next
    exact cell.trans_le (by simpa only [Nat.mul_comm h p] using next)⟩

def stationarySlotPayload {p h : Nat} (positive : 0<p) (w : Fin (p*h)) : Fin p :=
  ⟨w.val%p,Nat.mod_lt _ positive⟩

def stationarySlotOld {p h : Nat} (positive : 0<p) (w : Fin (p*h)) : Fin h :=
  ⟨w.val/p,(Nat.div_lt_iff_lt_mul positive).mpr
    (by simpa only [Nat.mul_comm p h] using w.isLt)⟩

theorem stationarySlotPayload_word {p h : Nat} (positive : 0<p)
    (payload : Fin p) (old : Fin h) :
    stationarySlotPayload positive (stationarySlotWord payload old)=payload := by
  apply Fin.ext
  exact Nat.mul_add_mod_of_lt payload.isLt

theorem stationarySlotOld_word {p h : Nat} (positive : 0<p)
    (payload : Fin p) (old : Fin h) :
    stationarySlotOld positive (stationarySlotWord payload old)=old := by
  apply Fin.ext
  change (old.val*p+payload.val)/p=old.val
  rw [Nat.mul_comm old.val p,Nat.mul_add_div positive,
    Nat.div_eq_of_lt payload.isLt,Nat.add_zero]

/-- Concrete three-row copy codec for the added slot payload plane.
The marker functions remain read-only and refer to old recorded endpoints.
Changing the payload cannot falsify any old guide, not merely the last bit. -/
def stationarySlotCopyCodec {p h b : Nat} (positive : 0<p)
    (lastA : Fin h → Bool) (lastB : Fin b → Bool) (dataB : Fin b → Fin p) :
    CopyCodec (p*h) b p h where
  lastA w := lastA (stationarySlotOld positive w)
  lastB := lastB
  payloadA := stationarySlotPayload positive
  payloadB := dataB
  protectedA := stationarySlotOld positive
  putA w payload := stationarySlotWord payload (stationarySlotOld positive w)
  putPayload w payload := stationarySlotPayload_word positive payload (stationarySlotOld positive w)
  putProtected w payload := stationarySlotOld_word positive payload (stationarySlotOld positive w)
  putLast w payload := congrArg lastA (stationarySlotOld_word positive payload (stationarySlotOld positive w))

/-- A uniform seed extension retains the exact old A tape, including left,
right, slot flags and any exponent field already installed below the plane. -/
theorem stationarySlotAugmentedSeedProjects {p h : Nat} (positive : 0<p)
    (old : Int → Fin h) (data : Int → Fin p) :
    (fun z => stationarySlotOld positive (stationarySlotWord (data z) (old z)))=old := by
  funext z
  exact stationarySlotOld_word positive (data z) (old z)

end TwoTapes.Physical.Preparation
