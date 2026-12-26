module
public import TwoTapes.Physical

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Scan a trusted A endpoint guide with a fixed A orientation.
B may advance in either orientation or stay. The only final-row
option is whether B pays one more move while A holds. -/
def signedRulerDriveTable {a b : Nat} (mark : Fin a → Bool)
    (moveA moveB : Motion) (advanceLast : Bool) : Table 2 a b :=
  fun q x y =>
    if q=0 then
      if mark x=true then ⟨1,x,y,.stay,if advanceLast then moveB else .stay⟩
      else ⟨0,x,y,moveA,moveB⟩
    else ⟨q,x,y,.stay,.stay⟩

def signedRulerAddress (base : Int) (move : Motion) (i : Nat) : Int :=
  base + move.delta * Int.ofNat i

private theorem signedAddressSucc (base : Int) (move : Motion) (i : Nat) :
    signedRulerAddress base move i+move.delta=signedRulerAddress base move (i+1) := by
  have plus : Int.ofNat (i+1)=Int.ofNat i+1 := rfl
  simp only [signedRulerAddress,plus,Int.mul_add,Int.mul_one,Int.add_assoc]

private theorem signedHold {n : Nat} (tape : Int → Fin n) (z : Int) :
    overwrite tape z (tape z)=tape := by
  funext i
  by_cases eq : i=z
  · subst i
    simp [overwrite]
  · simp [overwrite,eq]

/-- Exact every-tick signed walk, including ownership of the final
landing. It never reads any B navigation bit and changes neither
tape. h=1 is included; either fixed motion may be stay. -/
theorem signedRulerDriveRun {a b : Nat} (mark : Fin a → Bool)
    (moveA moveB : Motion) (advanceLast : Bool) (c : Configuration 2 a b)
    (h : Nat) (positive : 0<h) (start : c.state=0)
    (guide : ∀ i<h, mark (c.tapeA (signedRulerAddress c.headA moveA i))=decide (i+1=h))
    (ownsA ownsB : Int → Prop)
    (leaseA : ∀ i<h, ownsA (signedRulerAddress c.headA moveA i))
    (leaseB : ∀ i≤(if advanceLast then h else h-1), ownsB (signedRulerAddress c.headB moveB i)) :
    let T := signedRulerDriveTable (b := b) mark moveA moveB advanceLast
    let R := run T c
    (∀ t<h, R t=⟨0,c.tapeA,c.tapeB,signedRulerAddress c.headA moveA t,
        signedRulerAddress c.headB moveB t⟩) ∧
    R h=⟨1,c.tapeA,c.tapeB,signedRulerAddress c.headA moveA (h-1),
        signedRulerAddress c.headB moveB (if advanceLast then h else h-1)⟩ ∧
    (∀ t≤h, ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro T R
  let before (t : Nat) : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,
    signedRulerAddress c.headA moveA t,signedRulerAddress c.headB moveB t⟩
  have ordinary (t : Nat) (small : t+1<h) : step T (before t)=before (t+1) := by
    have low : mark (c.tapeA (signedRulerAddress c.headA moveA t))=false :=
      (guide t (by omega)).trans (decide_eq_false (by omega))
    have row : T 0 (c.tapeA (signedRulerAddress c.headA moveA t))
        (c.tapeB (signedRulerAddress c.headB moveB t))=
        ⟨0,c.tapeA (signedRulerAddress c.headA moveA t),c.tapeB (signedRulerAddress c.headB moveB t),
          moveA,moveB⟩ := by
      simp [T,signedRulerDriveTable,low]
    unfold step before
    dsimp only
    rw [row]
    dsimp only
    rw [signedHold,signedHold,signedAddressSucc,signedAddressSucc]
  have active (t : Nat) (small : t<h) : R t=before t := by
    induction t with
    | zero =>
      change c=before 0
      change c=⟨0,c.tapeA,c.tapeB,signedRulerAddress c.headA moveA 0,signedRulerAddress c.headB moveB 0⟩
      have addrZero (base : Int) (move : Motion) : signedRulerAddress base move 0=base := by
        exact (congrArg (fun z : Int => base+z) (Int.mul_zero move.delta)).trans (Int.add_zero base)
      rw [addrZero,addrZero,← start]
    | succ t ih =>
      change step T (R t)=before (t+1)
      rw [ih (by omega)]
      exact ordinary t small
  have last : R h=⟨1,c.tapeA,c.tapeB,signedRulerAddress c.headA moveA (h-1),
      signedRulerAddress c.headB moveB (if advanceLast then h else h-1)⟩ := by
    have ht : h-1+1=h := by omega
    have edge : mark (c.tapeA (signedRulerAddress c.headA moveA (h-1)))=true :=
      (guide (h-1) (by omega)).trans (decide_eq_true ht)
    have row : T 0 (c.tapeA (signedRulerAddress c.headA moveA (h-1)))
        (c.tapeB (signedRulerAddress c.headB moveB (h-1)))=
        ⟨1,c.tapeA (signedRulerAddress c.headA moveA (h-1)),
          c.tapeB (signedRulerAddress c.headB moveB (h-1)),.stay,
          if advanceLast then moveB else .stay⟩ := by
      simp [T,signedRulerDriveTable,edge]
    have enter : R h=step T (before (h-1)) := by
      have e := congrArg (step T) (active (h-1) (by omega))
      change R (h-1+1)=step T (before (h-1)) at e
      rw [ht] at e
      exact e
    rw [enter]
    unfold step before
    dsimp only
    rw [row]
    dsimp only
    rw [signedHold,signedHold]
    cases advanceLast
    · simp [Motion.delta]
    · simp only [Motion.delta,Int.add_zero]
      change (⟨1,c.tapeA,c.tapeB,signedRulerAddress c.headA moveA (h-1),
        signedRulerAddress c.headB moveB (h-1)+moveB.delta⟩ : Configuration 2 a b)=
        ⟨1,c.tapeA,c.tapeB,signedRulerAddress c.headA moveA (h-1),
          signedRulerAddress c.headB moveB h⟩
      rw [signedAddressSucc,ht]
  refine ⟨active,last,?_⟩
  intro t le
  by_cases live : t<h
  · rw [active t live]
    exact ⟨leaseA t live,leaseB t (by cases advanceLast <;> simp <;> omega)⟩
  · have endTime : t=h := by omega
    rw [endTime,last]
    exact ⟨leaseA (h-1) (by omega),leaseB _ (Nat.le_refl _)⟩

end TwoTapes.Physical.Preparation
