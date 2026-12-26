module
public import WindowTexUnitFiveRecordRoundRows

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texUnitEnteredReport {b k g : Nat}
    (symbol : Fin b → Fin k → Fin g) (actual : Fin 5 → Fin b) : Fin k → Fin g :=
  symbol (actual 2)

def texUnitReceivedLanding (move : Motion) : Fin 5 :=
  match move with | .left => 1 | .stay => 2 | .right => 3

/-- Not this round's transmitted reply. It is the next virtual scan,
computed for each signed move from the actual record memory and the
externally received command, after the current pre-move report. -/
def texUnitNextScan {b k g : Nat}
    (symbol : Fin b → Fin k → Fin g) (actual : Fin 5 → Fin b)
    (received : Fin k → Fin g × Motion) (j : Fin k) : Fin g :=
  match (received j).2 with
  | .left => symbol (actual 1) j
  | .stay => (received j).1
  | .right => symbol (actual 3) j

/-- Literal pre-move protocol data at the local unit boundary. The new
marks and the next scanned symbols come from the actual edited record
image, not from returning the old center symbol or consulting an action
before the current pending report is emitted. -/
theorem texUnitReceivedRoundNewScan {b k g : Nat}
    (symbol : Fin b → Fin k → Fin g) (marked : Fin b → Fin k → Bool)
    (putRecord : Fin b → (Fin k → Fin g) → (Fin k → Bool) → Fin b)
    (lens : ∀ w sy mk i, symbol (putRecord w sy mk) i=sy i ∧
      marked (putRecord w sy mk) i=mk i)
    (actual : Fin 5 → Fin b) (received : Fin k → Fin g × Motion) :
    let updated := fun i => texUnitSingleRoundRecord symbol putRecord (fun _ => received)
      (actual 2) (actual i) i
    (∀ i j, marked (updated i) j=decide (i.val=(texUnitReceivedLanding (received j).2).val)) ∧
    ∀ j, symbol (updated (texUnitReceivedLanding (received j).2)) j=
      texUnitNextScan symbol actual received j := by
  intro updated
  constructor
  · intro i j
    have fields := (texUnitSingleRoundRecordFields symbol marked putRecord lens
      (fun _ => received) (actual 2) (actual i) i j).2
    have landing : (texUnitReceivedLanding (received j).2).val =
        (match (received j).2 with | .left => 1 | .stay => 2 | .right => 3) := by
      cases (received j).2 <;> rfl
    exact fields.trans (congrArg (fun v : Nat => decide (i.val=v)) landing).symm
  · intro j
    let i := texUnitReceivedLanding (received j).2
    have fields := (texUnitSingleRoundRecordFields symbol marked putRecord lens
      (fun _ => received) (actual 2) (actual i) i j).1
    have payload (m : Motion) (s : Fin g) :
        (if (texUnitReceivedLanding m).val=2 then s
          else symbol (actual (texUnitReceivedLanding m)) j) =
        (match m with
        | .left => symbol (actual 1) j
        | .stay => s
        | .right => symbol (actual 3) j) := by
      cases m with
      | left =>
        exact ite_eq_right (show (texUnitReceivedLanding Motion.left).val ≠ 2 by decide)
      | stay =>
        exact ite_eq_left (show (texUnitReceivedLanding Motion.stay).val = 2 by decide)
      | right =>
        exact ite_eq_right (show (texUnitReceivedLanding Motion.right).val ≠ 2 by decide)
    exact fields.trans (payload (received j).2 (received j).1)

end TwoTapes.Physical.Preparation
