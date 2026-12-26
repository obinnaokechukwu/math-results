module
public import SharpSparseBases.AlgorithmMachineBitmap

/-! Actual one-row greedy scan of literal row-cover mask and current
covered mask. It consumes both, retaining reverse old/union masks
and a unary count of genuinely new covered targets. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GreedyMaskScan
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | row | covered | oldRev | unionRev | count deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | row | covered (r:Bool) | done | error deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def go (p:Phase):Stmt:=.goto fun _=>p
def machine :Phase→Stmt
  | .row=>.pop .row (fun _ x=>x) (.goto fun | some b=>.covered b | none=>.done)
  | .covered b=>.pop .covered (fun _ x=>x) (.branch Option.isSome
      (.push .oldRev (fun x=>x.getD false)
        (.push .unionRev (fun x=>b || x.getD false)
          (.branch (fun x=>b && !(x.getD false)) (.push .count (fun _=>false) (go .row)) (go .row))))
      (go .error))
  | .done | .error=>.halt
def owners (row covered oldRev unionRev count:List Bool):∀ k:Bank,List (Alphabet k)
  | .row=>row | .covered=>covered | .oldRev=>oldRev | .unionRev=>unionRev | .count=>count
def cfg (p:Option Phase) (r:Register) (row covered oldRev unionRev count:List Bool):Cfg:=
  ⟨p,r,owners row covered oldRev unionRev count⟩
def added (row covered:List Bool):ℕ := (List.zipWith (fun x y=>x && !y) row covered).count true
def merged (row covered:List Bool):List Bool:=List.zipWith (·||·) row covered
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by cases p <;> decide +revert
private theorem replicate_false_commute (n:ℕ) (xs:List Bool):
    List.replicate n false++false::xs=false::(List.replicate n false++xs):=by
  induction n with
  | zero=>rfl
  | succ n h=>simp only [List.replicate_succ,List.cons_append,List.cons.injEq];exact ⟨trivial,h⟩
set_option linter.unusedSimpArgs false in
theorem scan (row covered oldRev unionRev count:List Bool) (r:Register)
    (h:row.length=covered.length):
    Ticks (TM2.step machine) (2*row.length+2)
      (cfg (some .row) r row covered oldRev unionRev count)
      (cfg none none [] [] (covered.reverse++oldRev) ((merged row covered).reverse++unionRev)
        (List.replicate (added row covered) false++count)) := by
  induction row generalizing covered oldRev unionRev count r with
  | nil=>
    cases covered with
    | nil=>
      have h₁:TM2.step machine (cfg (some .row) r [] [] oldRev unionRev count)=
        some (cfg (some .done) none [] [] oldRev unionRev count):=by
        simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update]
      exact Ticks.cons h₁ (ticks_one (by rfl))
    | cons=>simp at h
  | cons x row ih=>
    cases covered with
    | nil=>simp at h
    | cons y covered=>
      have he:row.length=covered.length:=by simpa using h
      have h₁:TM2.step machine (cfg (some .row) r (x::row) (y::covered) oldRev unionRev count)=
        some (cfg (some (.covered x)) (some x) row (y::covered) oldRev unionRev count):=by
        simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update]
        funext k;cases k <;> rfl
      let count':=if x && !y then false::count else count
      have h₂:TM2.step machine (cfg (some (.covered x)) (some x) row (y::covered) oldRev unionRev count)=
        some (cfg (some .row) (some y) row covered (y::oldRev) ((x||y)::unionRev) count'):=by
        cases x <;> cases y <;> simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update,go,count'] <;>
          funext k <;> cases k <;> rfl
      have ht:=ticks_join (ticks_join (ticks_one h₁) (ticks_one h₂)) (ih covered (y::oldRev) ((x||y)::unionRev) count' (some y) he)
      cases x <;> cases y <;> simpa [added,merged,count',List.reverse_cons,List.append_assoc,List.count_cons,
        List.replicate_add,List.replicate_succ,replicate_false_commute,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

theorem encoded (row covered:List Bool) (r:Register) (h:row.length=covered.length):
    Ticks (TM2.step machine) (2*row.length+2) (cfg (some .row) r row covered [] [] [])
      (cfg none none [] [] covered.reverse (merged row covered).reverse (List.replicate (added row covered) false)) := by
  simpa using scan row covered [] [] [] r h
end SharpSparseBases.Algorithm.Binary.GreedyMaskScan
