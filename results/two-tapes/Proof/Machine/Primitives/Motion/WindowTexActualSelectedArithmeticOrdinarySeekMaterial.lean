module
public import WindowTexActualSelectedArithmeticClassMaterial
public import WindowGeneralTaggedSeek
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

private def texSelectedArithSeekLift {a b : Nat} (x : Configuration 2 a b) :
    Configuration 8 a b :=
  ⟨if x.state=0 then 2 else 3,x.tapeA,x.tapeB,x.headA,x.headB⟩

/-- Actual ordinary positive short exponent: the classifier's first
paid row is the original first seek tick (no extra clock). The true
high mark stops the same A-only seek, leaving B parked and both tapes
unchanged. The resulting mode3 is the genuine reverse author entry. -/
theorem texActualSelectedArithmeticOrdinarySeek {a b : Nat}
    (shortHi longHi widthLo widthHi : Fin a→Bool)
    (putWord : Fin b→Bool→Bool→Fin b)
    (c : Configuration 8 a b) (start : c.state=0)
    (ordinary : shortHi (c.tapeA c.headA)=false)
    (u : Nat) (positive : 0<u)
    (source : ∀ i<u,widthHi (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=u))
    (ownsA ownsB : Int→Prop)
    (aGrant : ∀ i<u,ownsA (c.headA+Int.ofNat i)) (bGrant : ownsB c.headB) :
    let T:=texActualSelectedPhysicalArithmeticTable shortHi longHi widthLo widthHi putWord
    let R:=run T c
    (∀ t≤u,
      let x:=R t
      x.state=(if t=0 then 0 else if t=u then 3 else 2) ∧
      x.headA=c.headA+Int.ofNat (min t (u-1)) ∧ x.headB=c.headB ∧
      x.tapeA=c.tapeA ∧ x.tapeB=c.tapeB ∧ ownsA x.headA ∧ ownsB x.headB) ∧
    (∀ t<u,(R t).state≠3) ∧ (R u).state=3 := by
  intro T R
  let seek := taggedSeekTable (b:=b) .a .forward widthHi (fun _=>false)
  let seed : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩
  let Q := run seek seed
  have chart : ∀ i<u,
      seekSees .a widthHi (fun _ : Fin b=>false)
        (seed.tapeA (SeekSide.aColumn .a .forward seed.headA i))
        (seed.tapeB (SeekSide.bColumn .a .forward seed.headB i))=decide (i+1=u) := source
  obtain ⟨visits,early,done⟩ := runTaggedSeek .a .forward widthHi (fun _ : Fin b=>false)
    seed u positive rfl chart ownsA ownsB aGrant (fun _ _=>bGrant)
  have initialStep : R 1=texSelectedArithSeekLift (Q 1) := by
    change step T c=texSelectedArithSeekLift (step seek seed)
    unfold step T seek texActualSelectedPhysicalArithmeticTable taggedSeekTable
    dsimp only
    rw [ite_eq_left start]
    have falseMark : ¬ shortHi (c.tapeA c.headA)=true := by rw [ordinary]; decide
    rw [ite_eq_right falseMark]
    by_cases high : widthHi (c.tapeA c.headA)=true
    · simp [high,texSelectedArithSeekLift,seed,seekSees]
    · simp [high,texSelectedArithSeekLift,seed,seekSees,SeekSide.aMotion,SeekSide.bMotion,CopyDirection.motion]
  have liveStep (x : Configuration 2 a b) (h : x.state=0) :
      step T (texSelectedArithSeekLift x)=texSelectedArithSeekLift (step seek x) := by
    unfold step T seek texActualSelectedPhysicalArithmeticTable taggedSeekTable texSelectedArithSeekLift
    simp only [h,ite_true]
    by_cases high : widthHi (x.tapeA x.headA)=true
    · simp [high,seekSees]
    · simp [high,seekSees,SeekSide.aMotion,SeekSide.bMotion,CopyDirection.motion]
  have same (t : Nat) (pos : 0<t) (cap : t≤u) : R t=texSelectedArithSeekLift (Q t) := by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases zero : t=0
      · subst t
        exact initialStep
      · have lt : t<u := by omega
        have ih' := ih (Nat.pos_of_ne_zero zero) lt.le
        calc
          R (t+1)=step T (R t) := rfl
          _=step T (texSelectedArithSeekLift (Q t)) := congrArg (step T) ih'
          _=texSelectedArithSeekLift (step seek (Q t)) := liveStep _ (early t lt)
          _=texSelectedArithSeekLift (Q (t+1)) := rfl
  have orbit (t : Nat) (cap : t≤u) :
      let x:=R t
      x.state=(if t=0 then 0 else if t=u then 3 else 2) ∧
      x.headA=c.headA+Int.ofNat (min t (u-1)) ∧ x.headB=c.headB ∧
      x.tapeA=c.tapeA ∧ x.tapeB=c.tapeB ∧ ownsA x.headA ∧ ownsB x.headB := by
    by_cases zero : t=0
    · subst t
      change c.state=(if (0:Nat)=0 then 0 else if 0=u then 3 else 2) ∧
        c.headA=c.headA+Int.ofNat (min 0 (u-1)) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
      have zeroAddress : c.headA=c.headA+Int.ofNat (min 0 (u-1)) := by simp
      have own : ownsA c.headA := by simpa using aGrant 0 positive
      exact ⟨start,zeroAddress,rfl,rfl,rfl,own,bGrant⟩
    · rw [same t (Nat.pos_of_ne_zero zero) cap]
      obtain ⟨mode,atA,atB,heldA,heldB,ownA,ownB⟩ := visits t cap
      refine ⟨?_,atA,atB,heldA,heldB,ownA,ownB⟩
      change (if (Q t).state=0 then 2 else 3)=(if t=0 then 0 else if t=u then 3 else 2)
      have q : (Q t).state=(if t=u then 1 else 0) := mode
      rw [q,ite_eq_right zero]
      by_cases last : t=u
      · simp [last]
      · simp [last]
  refine ⟨orbit,?_,?_⟩
  · intro t ht bad
    have mode := (orbit t ht.le).1
    rw [bad] at mode
    by_cases zero : t=0
    · rw [ite_eq_left zero] at mode
      exact (by decide : (3:Fin 8)≠0) mode
    · rw [ite_eq_right zero,ite_eq_right (Nat.ne_of_lt ht)] at mode
      exact (by decide : (3:Fin 8)≠2) mode
  · have mode := (orbit u (Nat.le_refl _)).1
    rw [ite_eq_right (Nat.ne_of_gt positive),ite_eq_left rfl] at mode
    exact mode

end TwoTapes.Physical.Preparation
