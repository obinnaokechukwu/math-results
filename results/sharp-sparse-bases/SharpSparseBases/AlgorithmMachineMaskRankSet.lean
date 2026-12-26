module
public import SharpSparseBases.AlgorithmMachineReverseMove
public import SharpSparseBases.AlgorithmMachineBitmap

/-! Set one selected rank in a forward Boolean membership bitmap.
The unary index is consumed by actual pops; exactly one existing
bitmap position is replaced by true, and the skipped prefix restored. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.MaskRankSet
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | index | mask | saved deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | index | skip | put | restore | done | error deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def go (p:Phase):Stmt:=.goto fun _=>p
def machine:Phase→Stmt
  | .index=>.pop .index (fun _ x=>x) (.branch Option.isSome (go .skip) (go .put))
  | .skip=>.pop .mask (fun _ x=>x) (.branch Option.isSome
      (.push .saved (fun x=>x.getD false) (go .index)) (go .error))
  | .put=>.pop .mask (fun _ x=>x) (.branch Option.isSome
      (.push .mask (fun _=>true) (go .restore)) (go .error))
  | .restore=>.pop .saved (fun _ x=>x) (.branch Option.isSome
      (.push .mask (fun x=>x.getD false) (go .restore)) (go .done))
  | .done | .error=>.halt
def owners (i m s:List Bool):∀ k:Bank,List (Alphabet k):=fun | .index=>i | .mask=>m | .saved=>s
def cfg (p:Option Phase) (r:Register) (i m s:List Bool):Cfg:=⟨p,r,owners i m s⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤2:=by cases p <;> decide
set_option linter.unusedSimpArgs false in
theorem skip_prefix (pre mask saved:List Bool) (r:Register):
    ∃ v,Ticks (TM2.step machine) (2*pre.length)
      (cfg (some .index) r (List.replicate pre.length false) (pre++mask) saved)
      (cfg (some .index) v [] mask (pre.reverse++saved)) := by
  induction pre generalizing saved r with
  | nil=>exact ⟨r,.nil _⟩
  | cons a pre ih=>
    have h₁:TM2.step machine (cfg (some .index) r (false::List.replicate pre.length false) (a::(pre++mask)) saved)=
      some (cfg (some .skip) (some false) (List.replicate pre.length false) (a::(pre++mask)) saved):=by
      simp [machine,cfg,owners,go,TM2.step,TM2.stepAux,Function.update]
      funext k;cases k <;> rfl
    have h₂:TM2.step machine (cfg (some .skip) (some false) (List.replicate pre.length false) (a::(pre++mask)) saved)=
      some (cfg (some .index) (some a) (List.replicate pre.length false) (pre++mask) (a::saved)):=by
      simp [machine,cfg,owners,go,TM2.step,TM2.stepAux,Function.update]
      funext k;cases k <;> rfl
    obtain ⟨v,ht⟩:=ih (a::saved) (some a)
    exact ⟨v,by simpa [List.replicate_succ,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using ticks_join (ticks_join (ticks_one h₁) (ticks_one h₂)) ht⟩
set_option linter.unusedSimpArgs false in
theorem restore (saved mask:List Bool) (r:Register):
    Ticks (TM2.step machine) (saved.length+2) (cfg (some .restore) r [] mask saved)
      (cfg none none [] (saved.reverse++mask) []) := by
  induction saved generalizing mask r with
  | nil=>
    have h₁:TM2.step machine (cfg (some .restore) r [] mask [])=some (cfg (some .done) none [] mask []):=by
      simp [machine,cfg,owners,go,TM2.step,TM2.stepAux]
    exact Ticks.cons h₁ (ticks_one (by rfl))
  | cons a saved ih=>
    have h:TM2.step machine (cfg (some .restore) r [] mask (a::saved))=
      some (cfg (some .restore) (some a) [] (a::mask) saved):=by
      simp [machine,cfg,owners,go,TM2.step,TM2.stepAux,Function.update]
      funext k;cases k <;> rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Ticks.cons h (ih (a::mask) (some a))
set_option linter.unusedSimpArgs false in
theorem encoded_split (pre tail:List Bool) (b:Bool) (r:Register):
    Ticks (TM2.step machine) (3*pre.length+4)
      (cfg (some .index) r (List.replicate pre.length false) (pre++b::tail) [])
      (cfg none none [] (pre++true::tail) []) := by
  obtain ⟨v,ht⟩:=skip_prefix pre (b::tail) [] r
  simp only [List.append_nil] at ht
  have h₁:TM2.step machine (cfg (some .index) v [] (b::tail) pre.reverse)=
    some (cfg (some .put) none [] (b::tail) pre.reverse):=by simp [machine,cfg,owners,go,TM2.step,TM2.stepAux]
  have h₂:TM2.step machine (cfg (some .put) none [] (b::tail) pre.reverse)=
    some (cfg (some .restore) (some b) [] (true::tail) pre.reverse):=by
      simp [machine,cfg,owners,go,TM2.step,TM2.stepAux,Function.update]
      funext k;cases k <;> rfl
  have h₃:=restore pre.reverse (true::tail) (some b)
  simp only [List.reverse_reverse,List.length_reverse] at h₃
  have hh:=ticks_join (ticks_join (ticks_join ht (ticks_one h₁)) (ticks_one h₂)) h₃
  convert hh using 1;omega

theorem encoded (mask:List Bool) (j:ℕ) (hj:j<mask.length) (r:Register):
    Ticks (TM2.step machine) (3*j+4)
      (cfg (some .index) r (List.replicate j false) mask [])
      (cfg none none [] (mask.set j true) []) := by
  let pre:=mask.take j
  let tail:=mask.drop (j+1)
  let b:=mask[j]
  have hp:pre.length=j:=by simp [pre,Nat.min_eq_left hj.le]
  have hs:mask=pre++b::tail:=by
    have h:=List.drop_eq_getElem_cons hj
    calc mask=mask.take j++mask.drop j:=(List.take_append_drop j mask).symm
         _=_:=by rw [h]
  have he:mask.set j true=pre++true::tail:=by
    rw [hs]
    rw [←hp]
    simp
  have ht:=encoded_split pre tail b r
  rw [hp,←hs,←he] at ht
  exact ht

end SharpSparseBases.Algorithm.Binary.MaskRankSet
