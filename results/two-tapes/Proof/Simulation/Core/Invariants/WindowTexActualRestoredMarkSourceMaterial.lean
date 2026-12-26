module
public import WindowTexActualStationarySourceLeftPhysicalMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The selected physical B mark is sought in state 5. The producing
mark-read row enters state 0 without movement; states 0–4 are the
actual two forward-B-left strokes and two A-only rewinds. This is a
fresh explicit actual table, not a missing historical source alias. -/
def texActualRestoredMarkSourceTable {a b : Nat}
    (marked : Fin b→Bool) (shortLow shortHigh : Fin a→Bool) : Table 6 a b :=
  fun q x y =>
    if seek : q=5 then
      if marked y then ⟨0,x,y,.stay,.stay⟩ else ⟨5,x,y,.stay,.right⟩
    else
      let row:=texStationarySourceLeftTable shortLow shortHigh
        ⟨q.val,by have fit:=q.isLt; have ne : q.val≠5 := fun h=>seek (Fin.ext h); omega⟩ x y
      ⟨row.state.castSucc,row.writeA,row.writeB,row.moveA,row.moveB⟩

def texActualRestoredMarkSourceEmbed {a b : Nat} (c : Configuration 5 a b) : Configuration 6 a b :=
  ⟨c.state.castSucc,c.tapeA,c.tapeB,c.headA,c.headB⟩

theorem texActualRestoredMarkSourceReplay {a b : Nat}
    (marked : Fin b→Bool) (shortLow shortHigh : Fin a→Bool)
    (c : Configuration 5 a b) :
    ∀ t,run (texActualRestoredMarkSourceTable marked shortLow shortHigh)
      (texActualRestoredMarkSourceEmbed c) t=
      texActualRestoredMarkSourceEmbed (run (texStationarySourceLeftTable shortLow shortHigh) c t) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    let x:=run (texStationarySourceLeftTable shortLow shortHigh) c t
    let T:=texActualRestoredMarkSourceTable marked shortLow shortHigh
    let y:=texActualRestoredMarkSourceEmbed x
    let row:=texStationarySourceLeftTable shortLow shortHigh x.state (x.tapeA x.headA) (x.tapeB x.headB)
    have notSeek : y.state≠5 := by
      intro bad
      have h:=congrArg Fin.val bad
      change x.state.val=5 at h
      omega
    have rowEq : T y.state (y.tapeA y.headA) (y.tapeB y.headB)=
        ⟨row.state.castSucc,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
      unfold T texActualRestoredMarkSourceTable
      rw [dite_eq_right notSeek]
      have mode : (⟨y.state.val,by change x.state.val<5; exact x.state.isLt⟩ : Fin 5)=x.state := Fin.ext rfl
      rw [mode]
      rfl
    change step T (run T (texActualRestoredMarkSourceEmbed c) t)=
      texActualRestoredMarkSourceEmbed (step (texStationarySourceLeftTable shortLow shortHigh) x)
    rw [ih]
    change step T y=_
    unfold step
    change (⟨_,_,_,_,_⟩ : Configuration 6 a b)=_
    rw [rowEq]
    rfl

/-- The read-only physical seek cannot finish early. The actual
terminal read is paid, and both entire tapes and the A head echo. -/
theorem texActualRestoredMarkSeekMeasured {a b : Nat}
    (marked : Fin b→Bool) (shortLow shortHigh : Fin a→Bool)
    (c : Configuration 6 a b) (center : Nat) (entry : c.state=5)
    (chart : ∀ i≤center,marked (c.tapeB (c.headB+Int.ofNat i))=decide (i=center)) :
    let R:=run (texActualRestoredMarkSourceTable marked shortLow shortHigh) c
    ∀ t≤center+1,R t=
      ⟨if t=center+1 then 0 else 5,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat (min t center)⟩ := by
  intro R t ht
  have hold {n : Nat} (w : Int→Fin n) (z : Int) : overwrite w z (w z)=w := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  induction t with
  | zero =>
    have early : (0:Nat)≠center+1 := by omega
    rw [ite_eq_right early,Nat.zero_min]
    change c=⟨5,c.tapeA,c.tapeB,c.headA,c.headB+0⟩
    rw [Int.add_zero]
    cases c with
    | mk state tapeA tapeB headA headB =>
      change state=5 at entry
      subst state
      rfl
  | succ t ih =>
    have cap : t≤center := by omega
    have early : t≠center+1 := by omega
    let x : Configuration 6 a b := ⟨5,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat t⟩
    have pose : R t=x := by
      rw [ih (by omega),ite_eq_right early,Nat.min_eq_left cap]
    have mark : marked (x.tapeB x.headB)=decide (t=center) := chart t cap
    let T:=texActualRestoredMarkSourceTable marked shortLow shortHigh
    have rowEq : T x.state (x.tapeA x.headA) (x.tapeB x.headB)=
        ⟨if t=center then 0 else 5,x.tapeA x.headA,x.tapeB x.headB,.stay,
          if t=center then .stay else .right⟩ := by
      unfold T texActualRestoredMarkSourceTable
      rw [dite_eq_left (show x.state=5 from rfl),mark]
      by_cases hit : t=center <;> simp [hit]
    change step T (R t)=_
    rw [pose]
    unfold step
    dsimp only
    rw [rowEq,hold,hold]
    by_cases hit : t=center
    · have endHere : t+1=center+1 := by omega
      rw [ite_eq_left hit,ite_eq_left hit,ite_eq_left endHere,Nat.min_eq_right (by omega)]
      simp [x,hit,Motion.delta]
    · have later : t+1≠center+1 := by omega
      rw [ite_eq_right hit,ite_eq_right hit,ite_eq_right later,Nat.min_eq_left (by omega)]
      change (⟨5,c.tapeA,c.tapeB,c.headA+0,c.headB+Int.ofNat t+1⟩ : Configuration 6 a b)=_
      rw [Int.add_zero]
      have cast : Int.ofNat (t+1)=Int.ofNat t+1 := Int.natCast_succ t
      rw [cast,Int.add_assoc]

end TwoTapes.Physical.Preparation
