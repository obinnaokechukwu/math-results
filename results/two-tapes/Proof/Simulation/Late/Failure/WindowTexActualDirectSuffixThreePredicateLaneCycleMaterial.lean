module
public import WindowTexActualRestoredMarkFindsSourceLeftMaterial
public import WindowTexOriginalDirectSuffixActualStagedLaneFields
public import WindowTexDirectSuffixActuallyReachesStationaryRecordLeft
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- One direct-suffix physical staging cycle on the fixed carrier.
The selected lane's real restored mark is scanned, its −2m source
radius located, the lane deposited in the carried A slot, then A
rewinds and B returns through the genuine parent header to D.
The phase IDs, not the runtime e/s/offset, are the finite control. -/
def texActualDirectSuffixThreePredicateLaneCycleTable {a b : Nat}
    (marked : Fin b → Bool) (shortLow shortHigh slotLow : Fin a → Bool)
    (copy : Table 2 a b) (home headerLast : Fin b → Bool) : Table 11 a b :=
  fun q x y =>
    if first : q.val<6 then
      let r := texActualRestoredMarkSourceTable marked shortLow shortHigh ⟨q.val,first⟩ x y
      ⟨if r.state=4 then (6 : Fin 11) else ⟨r.state.val,by have h := r.state.isLt; omega⟩,
        r.writeA,r.writeB,r.moveA,r.moveB⟩
    else if q.val=6 then
      let r := copy (0 : Fin 2) x y
      ⟨if r.state=1 then 7 else 6,r.writeA,r.writeB,r.moveA,r.moveB⟩
    else if q.val=7 then
      ⟨if slotLow x then 8 else 7,x,y,if slotLow x then .stay else .left,.stay⟩
    else if house : q.val<10 then
      let r := texDirectSuffixStationaryInletTable home headerLast ⟨q.val-8,by omega⟩ x y
      ⟨⟨8+r.state.val,by have h := r.state.isLt; omega⟩,r.writeA,r.writeB,r.moveA,r.moveB⟩
    else ⟨q,x,y,.stay,.stay⟩

def texOriginalDirectSuffixSourceCfg {a b : Nat} (c : Configuration 6 a b) : Configuration 11 a b :=
  ⟨if c.state=4 then (6 : Fin 11) else ⟨c.state.val,by have h := c.state.isLt; omega⟩,
    c.tapeA,c.tapeB,c.headA,c.headB⟩

/-- Physical source-left trace replay on the same bank. The only
retag occurs at the actual local final producing instruction. -/
theorem texActualDirectSuffixThreePredicateSourceReplay {a b : Nat}
    (marked : Fin b → Bool) (shortLow shortHigh slotLow : Fin a → Bool)
    (copy : Table 2 a b) (home headerLast : Fin b → Bool)
    (c : Configuration 6 a b) (paid : Nat)
    (early : ∀ t<paid,(run (texActualRestoredMarkSourceTable marked shortLow shortHigh) c t).state≠4) :
    let T := texActualDirectSuffixThreePredicateLaneCycleTable marked shortLow shortHigh slotLow copy home headerLast
    ∀ t≤paid,run T (texOriginalDirectSuffixSourceCfg c) t=
      texOriginalDirectSuffixSourceCfg (run (texActualRestoredMarkSourceTable marked shortLow shortHigh) c t) := by
  intro T t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    let x := run (texActualRestoredMarkSourceTable marked shortLow shortHigh) c t
    let z := texOriginalDirectSuffixSourceCfg x
    let aWord := x.tapeA x.headA
    let bWord := x.tapeB x.headB
    let r := texActualRestoredMarkSourceTable marked shortLow shortHigh x.state aWord bWord
    have away : x.state≠4 := early t (by omega)
    have val : z.state.val=x.state.val := by
      unfold z texOriginalDirectSuffixSourceCfg
      simp [away]
    have lo : z.state.val<6 := val.symm ▸ x.state.isLt
    have row : T z.state aWord bWord=
        ⟨if r.state=4 then 6 else ⟨r.state.val,by have h := r.state.isLt; omega⟩,
          r.writeA,r.writeB,r.moveA,r.moveB⟩ := by
      unfold T texActualDirectSuffixThreePredicateLaneCycleTable
      rw [dite_eq_left lo]
      have index : (⟨z.state.val,lo⟩ : Fin 6)=x.state := Fin.ext val
      exact congrArg (fun q : Fin 6 =>
        let u := texActualRestoredMarkSourceTable marked shortLow shortHigh q aWord bWord
        (⟨if u.state=4 then (6 : Fin 11) else ⟨u.state.val,by have h := u.state.isLt; omega⟩,
          u.writeA,u.writeB,u.moveA,u.moveB⟩ : Instruction 11 a b)) index
    change step T (run T (texOriginalDirectSuffixSourceCfg c) t)=
      texOriginalDirectSuffixSourceCfg (step (texActualRestoredMarkSourceTable marked shortLow shortHigh) x)
    rw [ih (by omega)]
    change step T z=_
    unfold step
    change (⟨_,_,_,_,_⟩ : Configuration 11 a b)=_
    have row' : T z.state (z.tapeA z.headA) (z.tapeB z.headB)=
        ⟨if r.state=4 then 6 else ⟨r.state.val,by have h := r.state.isLt; omega⟩,
          r.writeA,r.writeB,r.moveA,r.moveB⟩ := row
    rw [row']
    rfl

end TwoTapes.Physical.Preparation
