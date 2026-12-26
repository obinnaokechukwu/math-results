module
public import WindowTexCyclicMeasuredParkedBSeek
public import WindowUnaryBHeaderExit
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Direct-suffix read inlet. A parks at the actual selected slot while
B seeks the protected parent Bp guide, then pays the original unary
header exit to the actual stationary record-left D. Child Bc is not
used as a sentinel and no marker is inferred from head coordinates. -/
def texDirectSuffixStationaryInletTable {a b : Nat} (home last : Fin b → Bool) : Table 3 a b :=
  fun q x y =>
    if q=0 then ⟨if home y then 1 else 0,x,y,.stay,if home y then .stay else .left⟩
    else if q=1 then
      let r := unaryBHeaderExitTable last (0 : Fin 2) x y
      ⟨if r.state=1 then 2 else 1,r.writeA,r.writeB,r.moveA,r.moveB⟩
    else ⟨q,x,y,.stay,.stay⟩

theorem texDirectSuffixActuallyReachesStationaryRecordLeft {a b : Nat}
    (home last : Fin b → Bool) (c : Configuration 3 a b)
    (Bp : Int) (seek s : Nat) (seekPos : 0<seek) (sPos : 0<s)
    (entry : c.state=0)
    (target : signedRulerAddress c.headB .left (seek-1)=Bp)
    (homeChart : ∀ i<seek,home (c.tapeB (signedRulerAddress c.headB .left i))=decide (i+1=seek))
    (header : ∀ i<s,last (c.tapeB (Bp+Int.ofNat i))=decide (i+1=s))
    (ownsA ownsB : Int → Prop) (park : ownsA c.headA)
    (seekLease : ∀ i<seek,ownsB (signedRulerAddress c.headB .left i))
    (readLease : ∀ i≤s,ownsB (Bp+Int.ofNat i)) :
    let T := texDirectSuffixStationaryInletTable home last
    let R := run T c
    (∀ t<seek+s,(R t).state≠2) ∧
    R (seek+s)=⟨2,c.tapeA,c.tapeB,c.headA,Bp+Int.ofNat s⟩ ∧
    ∀ t≤seek+s,ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro T R
  have row (x : Fin a) (y : Fin b) :
      T 0 x y=⟨if home y then 1 else 0,x,y,.stay,if home y then .stay else .left⟩ := rfl
  obtain ⟨first,hit,pose,held⟩ := texMeasuredParkedBSeek T 0 1 home .left row c seek seekPos entry
    homeChart ownsA ownsB park seekLease
  let start : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,c.headA,Bp⟩
  let lift := fun x : Configuration 2 a b =>
    (⟨if x.state=0 then 1 else 2,x.tapeA,x.tapeB,x.headA,x.headB⟩ : Configuration 3 a b)
  have fixed := held seek (Nat.le_refl _)
  have seed : R seek=lift start := by
    have b : (R seek).headB=Bp := pose.trans target
    have mode : (R seek).state=1 := hit
    have atA : (R seek).headA=c.headA := fixed.1
    have tapeA : (R seek).tapeA=c.tapeA := fixed.2.1
    have tapeB : (R seek).tapeB=c.tapeB := fixed.2.2.1
    cases h : R seek
    rw [h] at mode b atA tapeA tapeB
    simp [lift,start]
    exact ⟨mode,tapeA,tapeB,atA,b⟩
  obtain ⟨frames,live,lastMode⟩ := unaryBHeaderExitMeasured last start s sPos rfl header ownsA ownsB park readLease
  have replay (t : Nat) (bound : t≤s) :
      R (seek+t)=lift (run (unaryBHeaderExitTable last) start t) := by
    induction t with
    | zero => exact seed
    | succ t ih =>
      let x := run (unaryBHeaderExitTable last) start t
      have x0 : x.state=0 := live t (by omega)
      change step T (R (seek+t))=lift (step (unaryBHeaderExitTable last) x)
      rw [ih (by omega)]
      let r := unaryBHeaderExitTable last x.state (x.tapeA x.headA) (x.tapeB x.headB)
      have range : r.state=0 ∨ r.state=1 := by
        have h := r.state.isLt
        by_cases zero : r.state.val=0
        · exact Or.inl (Fin.ext zero)
        · exact Or.inr (Fin.ext (by omega))
      have work : T (lift x).state (x.tapeA x.headA) (x.tapeB x.headB)=
          ⟨if r.state=0 then 1 else 2,r.writeA,r.writeB,r.moveA,r.moveB⟩ := by
        have st : (lift x).state=1 := by simp [lift,x0]
        rw [st]
        unfold T texDirectSuffixStationaryInletTable
        dsimp only
        change (⟨if (unaryBHeaderExitTable last 0 (x.tapeA x.headA) (x.tapeB x.headB)).state=1
          then 2 else 1,_,_,_,_⟩ : Instruction 3 a b)=_
        have row0 : unaryBHeaderExitTable last (0:Fin 2) (x.tapeA x.headA) (x.tapeB x.headB)=r := by
          change unaryBHeaderExitTable last 0 (x.tapeA x.headA) (x.tapeB x.headB)=
            unaryBHeaderExitTable last x.state (x.tapeA x.headA) (x.tapeB x.headB)
          rw [x0]
        rw [row0]
        rcases range with h | h <;> simp [h]
      unfold step
      dsimp only
      rw [work]
  refine ⟨?_,?_,?_⟩
  · intro t ht
    by_cases earlier : t<seek
    · rw [first t earlier]; decide
    · let i := t-seek
      have split : seek+i=t := by dsimp [i]; omega
      have cap : i<s := by dsimp [i]; omega
      rw [←split,replay i (Nat.le_of_lt cap)]
      have code := live i cap
      simp [lift,code]
  · rw [replay s (Nat.le_refl _)]
    have f := frames s (Nat.le_refl _)
    simp [lift,lastMode,f.2.1,f.2.2.1,f.2.2.2.1,f.2.2.2.2.1,start]
  · intro t h
    by_cases earlier : t≤seek
    · exact (held t earlier).2.2.2
    · let i := t-seek
      have split : seek+i=t := by dsimp [i]; omega
      have cap : i≤s := by dsimp [i]; omega
      rw [←split,replay i cap]
      exact (frames i cap).2.2.2.2.2

end TwoTapes.Physical.Preparation
