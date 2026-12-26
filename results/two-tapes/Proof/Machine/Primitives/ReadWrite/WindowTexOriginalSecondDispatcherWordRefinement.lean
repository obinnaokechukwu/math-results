module
public import WindowUnaryLiteralSecondRulerDispatch
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Separately named literal original dispatcher row refinement.
The original finite mode arithmetic, forward/zero guards, and
terminal are unchanged. Only the one real zero singleton write
is parameterized by the already-selected physical field writer.
This is not a recovery or an equality claim for the historical
missing current fixed-dispatcher module. -/
def texOriginalSecondDispatcherWordRefinement {a b : Nat}
    (stamp : Fin b→Fin b) (old : Table 116 a b) (second : Table 21 a b) : Table 138 a b :=
  fun q u v =>
    if q=114 then ⟨literalSecondNewMode 0,u,v,.stay,.stay⟩
    else if q=115 then ⟨116,u,stamp v,.stay,.stay⟩
    else if h : q.val<116 then
      let r := old ⟨q.val,h⟩ u v
      ⟨literalSecondOldMode r.state,r.writeA,r.writeB,r.moveA,r.moveB⟩
    else if q=116 then ⟨q,u,v,.stay,.stay⟩
    else
      let r := second (Fin.ofNat 21 (q.val-117)) u v
      ⟨literalSecondNewMode r.state,r.writeA,r.writeB,r.moveA,r.moveB⟩

/-- Exact native old raw specialization, not equality of unrelated
current and old raw carrier sizes. -/
theorem texOriginalSecondDispatcherWordRefinementNative {a b : Nat} (hb : 0<b)
    (old : Table 116 (ConsumedPackedA a) (ConsumedPackedB b))
    (second : Table 21 (ConsumedPackedA a) (ConsumedPackedB b)) :
    texOriginalSecondDispatcherWordRefinement (consumedPackedSeedB hb) old second=
      literalSecondRulerDispatch hb old second := rfl

theorem texOriginalSecondDispatcherWordRefinementPositiveRow {a b : Nat}
    (stamp : Fin b→Fin b) (old : Table 116 a b) (second : Table 21 a b)
    (x : Fin a) (y : Fin b) :
    texOriginalSecondDispatcherWordRefinement stamp old second 114 x y=
      ⟨literalSecondNewMode 0,x,y,.stay,.stay⟩ := rfl

theorem texOriginalSecondDispatcherWordRefinementZeroRow {a b : Nat}
    (stamp : Fin b→Fin b) (old : Table 116 a b) (second : Table 21 a b)
    (x : Fin a) (y : Fin b) :
    texOriginalSecondDispatcherWordRefinement stamp old second 115 x y=
      ⟨116,x,stamp y,.stay,.stay⟩ := rfl

theorem texOriginalSecondDispatcherWordRefinementTerminalRow {a b : Nat}
    (stamp : Fin b→Fin b) (old : Table 116 a b) (second : Table 21 a b)
    (x : Fin a) (y : Fin b) :
    texOriginalSecondDispatcherWordRefinement stamp old second 116 x y=
      ⟨116,x,y,.stay,.stay⟩ := rfl

theorem texOriginalSecondDispatcherWordRefinementOldRow {a b : Nat}
    (stamp : Fin b→Fin b) (old : Table 116 a b) (second : Table 21 a b)
    (q : Fin 116) (x : Fin a) (y : Fin b) (p : q≠114) (z : q≠115) :
    let row := old q x y
    texOriginalSecondDispatcherWordRefinement stamp old second (literalSecondOldMode q) x y=
      ⟨literalSecondOldMode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro row
  have p' : literalSecondOldMode q≠114 := by
    intro bad
    have eq := congrArg (fun v : Fin 138 => v.val) bad
    change q.val = 114 at eq
    exact p (Fin.ext eq)
  have z' : literalSecondOldMode q≠115 := by
    intro bad
    have eq := congrArg (fun v : Fin 138 => v.val) bad
    change q.val = 115 at eq
    exact z (Fin.ext eq)
  have bound : (literalSecondOldMode q).val<116 := q.isLt
  have index : (⟨(literalSecondOldMode q).val,bound⟩ : Fin 116)=q := rfl
  unfold texOriginalSecondDispatcherWordRefinement
  rw [ite_eq_right p',ite_eq_right z',dite_eq_left bound,index]

theorem texOriginalSecondDispatcherWordRefinementSecondRow {a b : Nat}
    (stamp : Fin b→Fin b) (old : Table 116 a b) (second : Table 21 a b)
    (q : Fin 21) (x : Fin a) (y : Fin b) :
    let row := second q x y
    texOriginalSecondDispatcherWordRefinement stamp old second (literalSecondNewMode q) x y=
      ⟨literalSecondNewMode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro row
  let u := literalSecondNewMode q
  have pos : u≠114 := by
    intro bad
    have e := congrArg Fin.val bad
    change 117+q.val=114 at e
    omega
  have zero : u≠115 := by
    intro bad
    have e := congrArg Fin.val bad
    change 117+q.val=115 at e
    omega
  have terminal : u≠116 := by
    intro bad
    have e := congrArg Fin.val bad
    change 117+q.val=116 at e
    omega
  have out : ¬u.val<116 := by change ¬(117+q.val<116); omega
  have sub : u.val-117=q.val := by change 117+q.val-117=q.val; omega
  have index : Fin.ofNat 21 q.val=q := Fin.ext (Nat.mod_eq_of_lt q.isLt)
  change texOriginalSecondDispatcherWordRefinement stamp old second u x y=_
  unfold texOriginalSecondDispatcherWordRefinement
  rw [ite_eq_right pos,ite_eq_right zero,dite_eq_right out,ite_eq_right terminal,sub,index]

end TwoTapes.Physical.Preparation
