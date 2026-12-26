module
public import WindowTexRefinedActualFixedBackwardPairs
public import WindowUnaryShortTwoRewindFirstDone
public import WindowPhysicalReadOnlyBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-! Faithful physical return bank: the original leftward exponent
transit and reanchor are implemented by the actual native signed
ruler pair, with genuine forward A, left B and stationary-B rewind.
No identification with the historical reflected table is asserted. -/

/-- Leave the *completed* deposit from the actual pair of high addresses.
First use the A slot-low and retained B record-left marker to rewind the
two 4m+1 spans, then use A's actual exponent to return to the header
anchor. The clock is 2(4m+1)+2e, with no implicit head moves. -/
def texActualCompletedDepositReturnEightMaterial {a b : Nat}
    (slotLow : Fin a → Bool) (recordLeft : Fin b → Bool) (firstExp lastExp : Fin a → Bool) :
    Table 8 a b :=
  phaseSpliceTable (unaryShortTwoRewindTable slotLow recordLeft)
    (signedRulerSweepPair firstExp lastExp .left .stay true false) (3 : Fin 4) (0 : Fin 4)

theorem texActualCompletedDepositReturnEightMeasuredMaterial {a b : Nat}
    (slotLow : Fin a → Bool) (recordLeft : Fin b → Bool) (firstExp lastExp : Fin a → Bool)
    (c : Configuration 2 a b) (S C : Int) (m e : Nat) (positive : 0<e) (entry : c.state=0)
    (aHigh : c.headA=S+Int.ofNat (4*m)) (bHigh : c.headB=C+Int.ofNat (4*m))
    (aLow : ∀ i≤4*m, slotLow (c.tapeA (S+Int.ofNat i))=decide (i=0))
    (bLow : ∀ i≤4*m, recordLeft (c.tapeB (C+Int.ofNat i))=decide (i=0))
    (exponent : ∀ i<e, let w := c.tapeA (S+Int.ofNat i)
      firstExp w=decide (i=0) ∧ lastExp w=decide (i+1=e))
    (ownsA ownsB : Int → Prop)
    (aSlotGrant : ∀ i≤4*m, ownsA (S+Int.ofNat i))
    (bRecordsGrant : ∀ i≤4*m, ownsB (C+Int.ofNat i))
    (aExponentGrant : ∀ i<e, ownsA (S+Int.ofNat i))
    (bToHeaderGrant : ∀ i≤e, ownsB (C-Int.ofNat i)) :
    let n := 4*m+1
    ReadOnlyBankRun (texActualCompletedDepositReturnEightMaterial slotLow recordLeft firstExp lastExp)
      (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 c)) (n+n+(e+e)) 7 S (C-Int.ofNat e) ownsA ownsB := by
  intro n
  let short := unaryShortTwoRewindTable slotLow recordLeft
  let next : Table 4 a b := signedRulerSweepPair firstExp lastExp .left .stay true false
  let lowPose : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,S,C⟩
  have nPos : 0<n := by dsimp [n]; omega
  have eq : n-1=4*m := by dsimp [n]
  have highA : c.headA=S+Int.ofNat (n-1) := by rw [eq]; exact aHigh
  have highB : c.headB=C+Int.ofNat (n-1) := by rw [eq]; exact bHigh
  have smaller (i : Nat) (hi : i<n) : i≤4*m := by dsimp [n] at hi; omega
  have aMark : ∀ i<n, slotLow (c.tapeA (S+Int.ofNat i))=decide (i=0) :=
    fun i h => aLow i (smaller i h)
  have bMark : ∀ i<n, recordLeft (c.tapeB (C+Int.ofNat i))=decide (i=0) :=
    fun i h => bLow i (smaller i h)
  have aGrant : ∀ i<n, ownsA (S+Int.ofNat i) := fun i h => aSlotGrant i (smaller i h)
  have bGrant : ∀ i<n, ownsB (C+Int.ofNat i) := fun i h => bRecordsGrant i (smaller i h)
  obtain ⟨terminal,no⟩ := unaryShortTwoRewindFirstDone slotLow recordLeft c S C n nPos
    entry highA highB aMark bMark ownsA ownsB aGrant bGrant
  obtain ⟨rowsA,rowsB,_,endA,endB⟩ := unaryShortTwoRewind slotLow recordLeft c S C n nPos
    entry highA highB aMark bMark ownsA ownsB aGrant bGrant
  let trace := run short (phaseSpliceOldCfg 2 c)
  have firstBank : ReadOnlyBankRun short (phaseSpliceOldCfg 2 c) (n+n) 3 S C ownsA ownsB := by
    refine ⟨no,?_,?_⟩
    · have frame := rowsB n nPos (Nat.le_refl _)
      have out : trace (n+n)=
          ⟨(trace (n+n)).state,(trace (n+n)).tapeA,(trace (n+n)).tapeB,
            (trace (n+n)).headA,(trace (n+n)).headB⟩ := by cases trace (n+n); rfl
      change trace (n+n)=_
      conv_lhs => rw [out]
      rw [show (trace (n+n)).state=3 from terminal,
        show (trace (n+n)).tapeA=c.tapeA from frame.2.2.1,
        show (trace (n+n)).tapeB=c.tapeB from frame.2.2.2.1,
        show (trace (n+n)).headA=S from endA,show (trace (n+n)).headB=C from endB]
      rfl
    · intro t ht
      by_cases early : t≤n
      · have visited := rowsA t early
        exact ⟨visited.2.2.2.2.1,visited.2.2.2.2.2⟩
      · let i := t-n
        have ip : 0<i := by omega
        have icap : i≤n := by omega
        have time : n+i=t := by omega
        rw [←time]
        have visited := rowsB i ip icap
        exact ⟨visited.2.2.2.2.1,visited.2.2.2.2.2⟩
  have secondBank : ReadOnlyBankRun next (phaseSpliceOldCfg 2 lowPose) (e+e) 3 S (C-Int.ofNat e) ownsA ownsB :=
    texRefinedActualFixedBackwardShortPair firstExp lastExp true lowPose e positive rfl exponent
      ownsA ownsB aExponentGrant bToHeaderGrant
  exact readOnlyBankAppend short next (phaseSpliceOldCfg 2 c) (n+n) (e+e) 3 0 3 S C
    S (C-Int.ofNat e) ownsA ownsB firstBank secondBank (by omega)

end TwoTapes.Physical.Preparation
