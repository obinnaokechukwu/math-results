module
public import SharpSparseBases.AlgorithmMachineBitmap
import Mathlib.Tactic

/-! Actual literal finite boolean mask intersection (covered requests
restricted to the current residual). Every output bit is pushed after two consumed input bits;
a reverse scratch is physically drained to preserve input order. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.MaskIntersection
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

inductive Mode | inter
deriving DecidableEq, Repr, Fintype

def bitOp (m:Mode) (x y:Bool):Bool :=
  match m with
  | .inter=>x && y

inductive Bank | left | right | rev | out
deriving DecidableEq, Repr, Fintype
inductive Phase | first (m:Mode) | second (m:Mode) (x:Bool) | drain | done | error
deriving DecidableEq, Repr, Fintype
instance : Inhabited Phase:=⟨.first .inter⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register

def go (q:Phase):Stmt:=.goto fun _=>q
def machine : Phase→Stmt
  | .first m=>.pop .left (fun _ b=>b) (.goto fun | none=>.drain | some x=>.second m x)
  | .second m x=>.pop .right (fun _ b=>b) (.branch Option.isSome
      (.push .rev (fun b=>bitOp m x (b.getD false)) (go (.first m))) (go .error))
  | .drain=>.pop .rev (fun _ b=>b) (.branch Option.isSome
      (.push .out (fun b=>b.getD false) (go .drain)) (go .done))
  | .done|.error=>.halt

def owners (xs ys rev out:List Bool):∀ k:Bank,List (Alphabet k)
  | .left=>xs | .right=>ys | .rev=>rev | .out=>out
def cfg (q:Option Phase) (r:Register) (xs ys rev out:List Bool):Cfg :=⟨q,r,owners xs ys rev out⟩

theorem stack_calls (q:Phase):stackCalls (machine q)≤2 := by
  cases q with
  | first m=>cases m;decide
  | second m x=>cases m;cases x <;> decide
  | drain=>decide
  | done=>decide
  | error=>decide

set_option linter.unusedSimpArgs false in
private theorem firstStep (m:Mode) (x:Bool) (xs ys rev out:List Bool) (r:Register) :
    TM2.step machine (cfg (some (.first m)) r (x::xs) ys rev out)=
      some (cfg (some (.second m x)) (some x) xs ys rev out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem secondStep (m:Mode) (x y:Bool) (xs ys rev out:List Bool) (r:Register) :
    TM2.step machine (cfg (some (.second m x)) r xs (y::ys) rev out)=
      some (cfg (some (.first m)) (some y) xs ys (bitOp m x y::rev) out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem firstEnd (m:Mode) (rev out:List Bool) (r:Register) :
    TM2.step machine (cfg (some (.first m)) r [] [] rev out)=
      some (cfg (some .drain) none [] [] rev out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

set_option linter.unusedSimpArgs false in
private theorem drainStep (x:Bool) (rev out:List Bool) (r:Register) :
    TM2.step machine (cfg (some .drain) r [] [] (x::rev) out)=
      some (cfg (some .drain) (some x) [] [] rev (x::out)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem drainEnd (out:List Bool) (r:Register) :
    TM2.step machine (cfg (some .drain) r [] [] [] out)=
      some (cfg (some .done) none [] [] [] out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

private theorem haltStep (out:List Bool) :
    TM2.step machine (cfg (some .done) none [] [] [] out)=some (cfg none none [] [] [] out) := rfl

theorem pairRun (m:Mode) (xs ys rev out:List Bool) (h:xs.length=ys.length) (r:Register) :
    ∃ r',Ticks (TM2.step machine) (2*xs.length)
      (cfg (some (.first m)) r xs ys rev out)
      (cfg (some (.first m)) r' [] [] ((List.zipWith (bitOp m) xs ys).reverse++rev) out) := by
  induction xs generalizing ys rev r with
  | nil=>
    cases ys with
    | nil=>exact ⟨r,.nil _⟩
    | cons=>simp at h
  | cons x xs ih=>
    cases ys with
    | nil=>simp at h
    | cons y ys=>
      have hh:xs.length=ys.length:=by simpa using h
      obtain ⟨r',hr⟩:=ih ys (bitOp m x y::rev) hh (some y)
      have h1:=ticks_one (firstStep m x xs (y::ys) rev out r)
      have h2:=ticks_one (secondStep m x y xs ys rev out (some x))
      exact ⟨r',by simpa [List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ticks_join (ticks_join h1 h2) hr⟩

theorem drainRun (rev out:List Bool) (r:Register) :
    ∃ r',Ticks (TM2.step machine) rev.length (cfg (some .drain) r [] [] rev out)
      (cfg (some .drain) r' [] [] [] (rev.reverse++out)) := by
  induction rev generalizing out r with
  | nil=>exact ⟨r,.nil _⟩
  | cons x rev ih=>
    obtain ⟨r',hr⟩:=ih (x::out) (some x)
    exact ⟨r',by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (drainStep x rev out r) hr⟩

theorem encoded_mask (m:Mode) (xs ys:List Bool) (h:xs.length=ys.length) (r:Register) :
    Ticks (TM2.step machine) (3*xs.length+3) (cfg (some (.first m)) r xs ys [] [])
      (cfg none none [] [] [] (List.zipWith (bitOp m) xs ys)) := by
  let z:=List.zipWith (bitOp m) xs ys
  obtain ⟨r₁,h₁⟩:=pairRun m xs ys [] [] h r
  simp only [List.append_nil] at h₁
  have h₂:=ticks_one (firstEnd m z.reverse [] r₁)
  obtain ⟨r₃,h₃⟩:=drainRun z.reverse [] none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h₃
  have h₄:=ticks_one (drainEnd z r₃)
  have h₅:=ticks_one (haltStep z)
  have hz:z.length=xs.length:=by simp [z,List.length_zipWith,h]
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join h₁ h₂) h₃) h₄) h₅
  rw [hz] at ht
  rw [show 3*xs.length+3=2*xs.length+1+xs.length+1+1 by omega]
  exact ht

/-- A fixed finite universe's bit mask represents exact membership. -/
theorem mask_inter {K:ℕ} (S T:Finset (Fin K)) :
    List.zipWith (bitOp .inter) (Bitmap.mask S) (Bitmap.mask T)=Bitmap.mask (S∩T) := by
  apply List.ext_getElem
  · simp [Bitmap.mask]
  · intro i h1 h2
    simp [Bitmap.mask,bitOp,List.getElem_zipWith,List.getElem_ofFn]

theorem encoded_inter {K:ℕ} (S T:Finset (Fin K)) (r:Register) :
    Ticks (TM2.step machine) (3*K+3) (cfg (some (.first .inter)) r (Bitmap.mask S) (Bitmap.mask T) [] [])
      (cfg none none [] [] [] (Bitmap.mask (S∩T))) := by
  simpa [Bitmap.mask_length,mask_inter] using encoded_mask .inter (Bitmap.mask S) (Bitmap.mask T) (by simp [Bitmap.mask_length]) r

end SharpSparseBases.Algorithm.Binary.MaskIntersection
