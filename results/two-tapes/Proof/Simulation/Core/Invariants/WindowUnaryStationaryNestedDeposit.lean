module
public import WindowUnaryStationarySourceDrivenCopy

@[expose] public section
namespace TwoTapes.Physical.Preparation

private def nestedExchangeCfg {k a b : Nat} (c : Configuration k a b) : Configuration k b a :=
  ⟨c.state,c.tapeB,c.tapeA,c.headB,c.headA⟩

def nestedExchangeTable {k a b : Nat} (T : Table k a b) : Table k b a :=
  fun q y x =>
    let row := T q x y
    ⟨row.state,row.writeB,row.writeA,row.moveB,row.moveA⟩

private theorem nestedExchangeRun {k a b : Nat} (T : Table k a b) (c : Configuration k a b)
    (t : Nat) : run (nestedExchangeTable T) (nestedExchangeCfg c) t=nestedExchangeCfg (run T c t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change step (nestedExchangeTable T) (run (nestedExchangeTable T) (nestedExchangeCfg c) t)=
      nestedExchangeCfg (step T (run T c t))
    rw [ih]
    rfl

/-- Native A-to-B deposit, driven only by the real A slot endpoint.
The prior packed B symbol, including the return/header/guide lanes,
is never overwritten by the newly installed child-record plane. -/
def stationaryNestedDepositTable {p h g : Nat} (hp : 0<p) :
    Table 2 (2*(p*h)) (2*(p*g)) :=
  nestedExchangeTable (stationarySourceDrivenCopy (h := g) hp (stationarySlotPayload hp))

theorem stationaryNestedDepositRun {p h g : Nat} (hp : 0<p)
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
    (∀ t<n, (R t).state=0) ∧
    (R n).state=1 ∧ (R n).headA=S+Int.ofNat (4*m) ∧ (R n).headB=C+Int.ofNat (4*m) ∧
    (∀ t≤n, (R t).tapeA=seed.tapeA ∧ ownsA (R t).headA ∧ ownsB (R t).headB ∧
      (∀ x, (R t).tapeB x≠seed.tapeB x → writableRecords x)) ∧
    (∀ i≤4*m, stationaryTaggedSlotData hp ((R n).tapeB (C+Int.ofNat i))=
      stationaryTaggedSlotData hp (seed.tapeA (S+Int.ofNat i)) ∧
      stationaryTaggedSlotLast ((R n).tapeB (C+Int.ofNat i))=(if i=4*m then (1 : Fin 2) else 0)) ∧
    (∀ x, stationaryTaggedSlotOld hp ((R n).tapeB x)=stationaryTaggedSlotOld hp (seed.tapeB x)) ∧
    (∀ x, (∀ i≤4*m, x≠C+Int.ofNat i) → (R n).tapeB x=seed.tapeB x) := by
  intro n R
  let P : Table 2 (2*(p*g)) (2*(p*h)) := stationarySourceDrivenCopy hp (stationarySlotPayload hp)
  let start := nestedExchangeCfg seed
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
  obtain ⟨early,done,paid⟩ :=
    stationarySourceDrivenCopyRun hp (stationarySlotPayload hp) start n pos entry src
      ownsB ownsA writableRecords aGrant bGrant
  have seedEq : nestedExchangeCfg start=seed := by cases seed; rfl
  have replay (t : Nat) : R t=nestedExchangeCfg (X t) := by
    have eq := nestedExchangeRun P start t
    rw [seedEq] at eq
    exact eq
  have terminal : StationarySourceDrivenCopyFrame hp (stationarySlotPayload hp) n n start (X n) :=
    (paid n (Nat.le_refl _)).1
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t before
    rw [replay t]
    exact early t before
  · rw [replay n]
    exact done
  · rw [replay n]
    have e := terminal.poseB
    change (X n).headB=seed.headA+Int.ofNat (min n (n-1)) at e
    rw [Nat.min_eq_right (Nat.sub_le _ _),atSlot] at e
    exact e
  · rw [replay n]
    have e := terminal.poseA
    change (X n).headA=seed.headB+Int.ofNat (min n (n-1)) at e
    rw [Nat.min_eq_right (Nat.sub_le _ _),atRecords] at e
    exact e
  · intro t cap
    rw [replay t]
    have e := paid t cap
    exact ⟨e.1.holdB,e.2.2.1,e.2.1,e.2.2.2⟩
  · intro i cap
    rw [replay n]
    have datum := terminal.data i (by omega)
    have high := terminal.edge i (by omega)
    change stationaryTaggedSlotData hp ((X n).tapeA (seed.headB+Int.ofNat i))=
      stationaryTaggedSlotData hp (seed.tapeA (seed.headA+Int.ofNat i)) at datum
    change stationaryTaggedSlotLast ((X n).tapeA (seed.headB+Int.ofNat i))=
      (if i+1=n then (1 : Fin 2) else 0) at high
    rw [atRecords,atSlot] at datum
    rw [atRecords] at high
    have e : (i+1=n) ↔ (i=4*m) := by omega
    refine ⟨datum,?_⟩
    by_cases last : i=4*m
    · rw [ite_eq_left (e.mpr last)] at high
      rw [ite_eq_left last]
      exact high
    · rw [ite_eq_right (fun later => last (e.mp later))] at high
      rw [ite_eq_right last]
      exact high
  · intro x
    rw [replay n]
    exact terminal.oldA x
  · intro x off
    rw [replay n]
    apply terminal.outside x
    intro i before
    change x≠seed.headB+Int.ofNat i
    rw [atRecords]
    exact off i (by omega)

end TwoTapes.Physical.Preparation
