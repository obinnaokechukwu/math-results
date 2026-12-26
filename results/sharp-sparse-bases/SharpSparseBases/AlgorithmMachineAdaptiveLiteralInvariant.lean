module
public import SharpSparseBases.AlgorithmMachineAdaptiveRationalEntry
import Mathlib.Tactic
/-! Actual immutable source frame for the adaptive rational host.
The fields shared with feedback are exactly in the round projection;
all other source owners are preserved by the checked physical frame.
The raw-specific invariant is initialized from the actual raw output,
not supplied by the candidate generator. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
open SharpSparseBases.Algorithm RawSmallSource RawAuxiliarySource AxisClearedWeights
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] {X:Type}
def outside (b:RawRationalGlobal.Bank d):Prop:=∀k,(Sum.inl b:Bank d X)≠roundSlot k
theorem outside_A:outside (X:=X) (RawRationalGlobal.AKey d):=by
  intro k e
  cases k with
  | inner k=>cases k with
    | list k=>cases k with
      | child k=>cases k with | static f=>cases f <;> cases e | _=>cases e
      | _=>cases e
    | _=>cases e
  | _=>cases e
theorem outside_min:outside (X:=X) (RawRationalGlobal.minKey d):=by
  intro k e
  cases k with
  | inner k=>cases k with
    | list k=>cases k with
      | child k=>cases k with | static f=>cases f <;> cases e | _=>cases e
      | _=>cases e
    | _=>cases e
  | _=>cases e
theorem outside_original:outside (X:=X) (RawRationalGlobal.originalKey d):=by
  intro k e
  cases k with
  | inner k=>cases k with
    | list k=>cases k with
      | child k=>cases k with | static f=>cases f <;> cases e | _=>cases e
      | _=>cases e
    | _=>cases e
  | _=>cases e
theorem outside_axis (i:Fin (d+2)):outside (X:=X) (.ready (.raw (RawRationalInput.maskSlot (.axis i)))):=by
  intro k e
  cases k with
  | inner k=>cases k with
    | list k=>cases k with
      | child k=>cases k with | static f=>cases f <;> cases e | _=>cases e
      | _=>cases e
    | _=>cases e
  | _=>cases e
theorem outside_radix (i:Fin (d+2)):outside (X:=X) (.ready (.raw (RawRationalInput.maskSlot (.radix i)))):=by
  intro k e
  cases k with
  | inner k=>cases k with
    | list k=>cases k with
      | child k=>cases k with | static f=>cases f <;> cases e | _=>cases e
      | _=>cases e
    | _=>cases e
  | _=>cases e
theorem outside_unit:outside (d:=d) (X:=X) (.ready (RawRationalReady.costSlot .unit)):=by
  intro k e
  cases k with
  | inner k=>cases k with
    | list k=>cases k with
      | child k=>cases k with | static f=>cases f <;> cases e | _=>cases e
      | _=>cases e
    | _=>cases e
  | _=>cases e
def literalInvariant (order:∀i,List (Z i)) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (fr:Fin (d+2)→Fraction) (w:ℕ) (s:Bank d X→List Bool):Prop:=
  let sizes:=axisSizes R N order
  let qs:=reqs order inc
  s (.inl (RawRationalGlobal.AKey d))=UnaryCeilDiv.tok (actualA (sourceVolume (R:=R) (Z:=Z)) (orderedThin inc)) ∧
  s (.inl (RawRationalGlobal.minKey d))=UnaryMin.tokens (representativeMin (orderedThin inc)) ∧
  s (.inl (RawRationalGlobal.originalKey d))=Recount.recountWire qs ∧
  (∀i,s (.inl (.ready (.raw (RawRationalInput.maskSlot (.axis i)))))=List.replicate (sizes i) true) ∧
  (∀i,s (.inl (.ready (.raw (RawRationalInput.maskSlot (.radix i)))))=List.replicate (sizes i-1) false) ∧
  s (.inl (.ready (RawRationalReady.costSlot .unit)))=bits w 1 ∧
  (∀k,outside (X:=X) (.ready (.raw (RawRationalInput.maskSlot k)))→
    s (.inl (.ready (.raw (RawRationalInput.maskSlot k))))=(InitialMasks.output sizes C).stk k) ∧
  (∀k,outside (X:=X) (.ready (RawRationalReady.costSlot k))→
    s (.inl (.ready (RawRationalReady.costSlot k)))=(RawRationalCosts.output sizes fr w N).stk k)
theorem literal_init (order:∀i,List (Z i)) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (fr:Fin (d+2)→Fraction)
    (w:ℕ) (s:RawRationalGlobal.Bank d→List Bool) (h:rawSnapshot order inc fr w s):
    literalInvariant (X:=X) order inc fr w (rawOwners s):=by
  obtain ⟨hA,hM,_,hMask,_,hOrig,hCost⟩:=h
  exact ⟨hA,hM,hOrig .incidence,fun i=>hMask (.axis i),fun i=>hMask (.radix i),hCost .unit,
    fun k _=>hMask k,fun k _=>hCost k⟩
theorem literal_preserved (order:∀i,List (Z i)) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (fr:Fin (d+2)→Fraction)
    (w:ℕ) (s z:Bank d X→List Bool) (h:literalInvariant order inc fr w s)
    (hf:∀j,(∀k,j≠roundSlot k)→z j=s j):
    literalInvariant order inc fr w z:=by
  obtain ⟨hA,hM,hO,hAxis,hRad,hU,hMasks,hCosts⟩:=h
  exact ⟨(hf _ outside_A).trans hA,(hf _ outside_min).trans hM,(hf _ outside_original).trans hO,
    fun i=>(hf _ (outside_axis i)).trans (hAxis i),fun i=>(hf _ (outside_radix i)).trans (hRad i),
    (hf _ outside_unit).trans hU,fun k hk=>(hf _ hk).trans (hMasks k hk),fun k hk=>(hf _ hk).trans (hCosts k hk)⟩
end SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
