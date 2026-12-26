module
public import WindowUnaryStationaryNestedDeposit
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

private def texOriginalDirectDepositMirror {k a b : Nat} (c : Configuration k a b) : Configuration k b a :=
  ⟨c.state,c.tapeB,c.tapeA,c.headB,c.headA⟩

private theorem texOriginalDirectDepositMirrorRun {k a b : Nat} (T : Table k a b) (c : Configuration k a b)
    (t : Nat) : run (nestedExchangeTable T) (texOriginalDirectDepositMirror c) t=texOriginalDirectDepositMirror (run T c t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change step (nestedExchangeTable T) (run (nestedExchangeTable T) (texOriginalDirectDepositMirror c) t)=
      texOriginalDirectDepositMirror (step T (run T c t))
    rw [ih]
    rfl

/-- Original measured source-driven deposit exports the exact scanned
positions at every prefix, not just the final two addresses. These
positions justify the authorized physical record-left plane author. -/
theorem texOriginalDirectRawDepositPrefixPoses {p h g : Nat} (hp : 0<p)
    (seed : Configuration 2 (2*(p*h)) (2*(p*g)))
    (S C : Int) (m : Nat) (entry : seed.state=0)
    (atSlot : seed.headA=S) (atRecords : seed.headB=C)
    (chart : ∀ i≤4*m,
      stationaryTaggedSlotLast (seed.tapeA (S+Int.ofNat i))=(if i=4*m then (1 : Fin 2) else 0))
    (ownsA ownsB writableRecords : Int → Prop)
    (grantA : ∀ i≤4*m, ownsA (S+Int.ofNat i))
    (grantB : ∀ i≤4*m, ownsB (C+Int.ofNat i) ∧ writableRecords (C+Int.ofNat i)) :
    let n := 4*m+1
    let R := run (stationaryNestedDepositTable hp) seed
    ∀ t≤n,(R t).headA=S+Int.ofNat (min t (n-1)) ∧
      (R t).headB=C+Int.ofNat (min t (n-1)) := by
  intro n R
  let P : Table 2 (2*(p*g)) (2*(p*h)) := stationarySourceDrivenCopy hp (stationarySlotPayload hp)
  let start := texOriginalDirectDepositMirror seed
  let X := run P start
  have src (i : Nat) (inside : i<n) :
      stationarySlotPayload (by decide : 0<2) (start.tapeB (start.headB+Int.ofNat i))=
        (if i+1=n then (1 : Fin 2) else 0) := by
    change stationaryTaggedSlotLast (seed.tapeA (seed.headA+Int.ofNat i))=_
    rw [atSlot]
    have actual := chart i (by omega)
    have e : (i=4*m) ↔ (i+1=n) := by omega
    by_cases last : i=4*m
    · rw [ite_eq_left last] at actual
      rw [ite_eq_left (e.mp last)]
      exact actual
    · rw [ite_eq_right last] at actual
      rw [ite_eq_right (fun later => last (e.mpr later))]
      exact actual
  have aGrant (i : Nat) (inside : i<n) :
      ownsB (start.headA+Int.ofNat i) ∧ writableRecords (start.headA+Int.ofNat i) := by
    change ownsB (seed.headB+Int.ofNat i) ∧ writableRecords (seed.headB+Int.ofNat i)
    rw [atRecords]
    exact grantB i (by omega)
  have bGrant (i : Nat) (inside : i<n) : ownsA (start.headB+Int.ofNat i) := by
    change ownsA (seed.headA+Int.ofNat i)
    rw [atSlot]
    exact grantA i (by omega)
  have pos : 0<n := by omega
  obtain ⟨_,_,paid⟩ :=
    stationarySourceDrivenCopyRun hp (stationarySlotPayload hp) start n pos entry src
      ownsB ownsA writableRecords aGrant bGrant
  have seedEq : texOriginalDirectDepositMirror start=seed := by cases seed; rfl
  have replay (t : Nat) : R t=texOriginalDirectDepositMirror (X t) := by
    have eq := texOriginalDirectDepositMirrorRun P start t
    rw [seedEq] at eq
    exact eq
  intro t cap
  rw [replay t]
  have f := (paid t cap).1
  have a : (X t).headB=seed.headA+Int.ofNat (min t (n-1)) := f.poseB
  have b : (X t).headA=seed.headB+Int.ofNat (min t (n-1)) := f.poseA
  rw [atSlot] at a
  rw [atRecords] at b
  exact ⟨a,b⟩

end TwoTapes.Physical.Preparation
