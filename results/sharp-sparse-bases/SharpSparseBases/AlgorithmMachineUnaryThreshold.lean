module
public import SharpSparseBases.AlgorithmMachineCountedStackCompiler

/-! Actual unary threshold comparison: consumes count tokens, restores
threshold tokens, and returns finite success exactly t≤count. Paired
pop and paid restore on the original owners; no integer control label. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.UnaryThreshold
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | count | threshold | saved deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | threshold | count | restore (ok:Bool) | drain (ok:Bool) | emit (ok:Bool) | done
deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def go (p:Phase):Stmt:=.goto fun _=>p
def machine :Phase→Stmt
  | .threshold=>.pop .threshold (fun _ x=>x) (.branch Option.isSome
      (.push .saved (fun _=>false) (go .count)) (go (.restore true)))
  | .count=>.pop .count (fun _ x=>x) (.branch Option.isSome (go .threshold) (go (.restore false)))
  | .restore ok=>.pop .saved (fun _ x=>x) (.branch Option.isSome
      (.push .threshold (fun _=>false) (go (.restore ok))) (go (.drain ok)))
  | .drain ok=>.pop .count (fun _ x=>x) (.branch Option.isSome (go (.drain ok)) (go (.emit ok)))
  | .emit ok=>.load (fun _=>some ok) (go .done)
  | .done=>.halt
def z (n:ℕ):List Bool:=List.replicate n false
def owners (c t s:List Bool):∀ k:Bank,List (Alphabet k)
  | .count=>c | .threshold=>t | .saved=>s
def cfg (p:Option Phase) (r:Register) (c t s:List Bool):Cfg:=⟨p,r,owners c t s⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤2:=by cases p <;> decide +revert
set_option linter.unusedSimpArgs false in
private theorem testPair (c t s:ℕ) (r:Register):
    Ticks (TM2.step machine) 2 (cfg (some .threshold) r (z (c+1)) (z (t+1)) (z s))
      (cfg (some .threshold) (some false) (z c) (z t) (z (s+1))) := by
  have h₁:TM2.step machine (cfg (some .threshold) r (z (c+1)) (z (t+1)) (z s))=
    some (cfg (some .count) (some false) (z (c+1)) (z t) (z (s+1))):=by
      simp [machine,cfg,owners,go,TM2.step,TM2.stepAux,Function.update,z,List.replicate_succ]
      funext k;cases k <;> rfl
  have h₂:TM2.step machine (cfg (some .count) (some false) (z (c+1)) (z t) (z (s+1)))=
    some (cfg (some .threshold) (some false) (z c) (z t) (z (s+1))):=by
      simp [machine,cfg,owners,go,TM2.step,TM2.stepAux,Function.update,z,List.replicate_succ]
      funext k;cases k <;> rfl
  exact Ticks.cons h₁ (ticks_one h₂)
set_option linter.unusedSimpArgs false in
theorem paired (c t s m:ℕ) (r:Register):
    Ticks (TM2.step machine) (2*m) (cfg (some .threshold) r (z (c+m)) (z (t+m)) (z s))
      (cfg (some .threshold) (if m=0 then r else some false) (z c) (z t) (z (s+m))) := by
  induction m generalizing s r with
  | zero=>simp;exact .nil _
  | succ m ih=>
    have h₁:=testPair (c+m) (t+m) s r
    have h₂:=ih (s+1) (some false)
    have he:(if m=0 then some false else some false)=(some false : Register):=by split <;> rfl
    rw [he] at h₂
    have h:=ticks_join h₁ h₂
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_succ] using h
set_option linter.unusedSimpArgs false in
theorem restore (ok:Bool) (c t s:ℕ) (r:Register):
    Ticks (TM2.step machine) (s+1) (cfg (some (.restore ok)) r (z c) (z t) (z s))
      (cfg (some (.drain ok)) none (z c) (z (t+s)) []) := by
  induction s generalizing t r with
  | zero=>
    have h:TM2.step machine (cfg (some (.restore ok)) r (z c) (z t) (z 0))=
      some (cfg (some (.drain ok)) none (z c) (z t) []):=by simp [machine,cfg,owners,go,TM2.step,TM2.stepAux,z]
    exact ticks_one h
  | succ s ih=>
    have h:TM2.step machine (cfg (some (.restore ok)) r (z c) (z t) (z (s+1)))=
      some (cfg (some (.restore ok)) (some false) (z c) (z (t+1)) (z s)):=by
      simp [machine,cfg,owners,go,TM2.step,TM2.stepAux,z,List.replicate_succ,Function.update]
      funext k;cases k <;> rfl
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Ticks.cons h (ih (t+1) (some false))
set_option linter.unusedSimpArgs false in
theorem drain (ok:Bool) (c t:ℕ) (r:Register):
    Ticks (TM2.step machine) (c+3) (cfg (some (.drain ok)) r (z c) (z t) [])
      (cfg none (some ok) [] (z t) []) := by
  induction c generalizing r with
  | zero=>
    have h₁:TM2.step machine (cfg (some (.drain ok)) r (z 0) (z t) [])=some (cfg (some (.emit ok)) none [] (z t) []):=by
      simp [machine,cfg,owners,go,TM2.step,TM2.stepAux,z]
    have h₂:TM2.step machine (cfg (some (.emit ok)) none [] (z t) [])=some (cfg (some .done) (some ok) [] (z t) []):=rfl
    exact Ticks.cons h₁ (Ticks.cons h₂ (ticks_one (by rfl)))
  | succ c ih=>
    have h:TM2.step machine (cfg (some (.drain ok)) r (z (c+1)) (z t) [])=some (cfg (some (.drain ok)) (some false) (z c) (z t) []):=by
      simp [machine,cfg,owners,go,TM2.step,TM2.stepAux,z,List.replicate_succ,Function.update]
      funext k;cases k <;> rfl
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Ticks.cons h (ih (some false))
set_option linter.unusedSimpArgs false in
theorem encoded (c t:ℕ) (r:Register):
    ∃ n≤3*t+c+7,Ticks (TM2.step machine) n (cfg (some .threshold) r (z c) (z t) [])
      (cfg none (some (decide (t≤c))) [] (z t) []) := by
  by_cases h:t≤c
  · let a:=c-t
    have ha:a+t=c:=Nat.sub_add_cancel h
    have hp:=paired a 0 0 t r
    simp only [ha,Nat.zero_add] at hp
    have h₁:TM2.step machine (cfg (some .threshold) (if t=0 then r else some false) (z a) (z 0) (z t))=
      some (cfg (some (.restore true)) none (z a) [] (z t)):=by simp [machine,cfg,owners,go,TM2.step,TM2.stepAux,z]
    have h₂:=restore true a 0 t none
    simp only [Nat.zero_add] at h₂
    have h₃:=drain true a t none
    have hh:=ticks_join (ticks_join (ticks_join hp (ticks_one h₁)) h₂) h₃
    exact ⟨2*t+1+(t+1)+(a+3),by omega,by simpa [h,z] using hh⟩
  · let a:=t-c-1
    have ha:a+1+c=t:=by omega
    have hp:=paired 0 (a+1) 0 c r
    simp only [Nat.zero_add,ha] at hp
    have h₁:TM2.step machine (cfg (some .threshold) (if c=0 then r else some false) (z 0) (z (a+1)) (z c))=
      some (cfg (some .count) (some false) [] (z a) (z (c+1))):=by
      simp [machine,cfg,owners,go,TM2.step,TM2.stepAux,z,List.replicate_succ,Function.update]
      funext k;cases k <;> rfl
    have h₂:TM2.step machine (cfg (some .count) (some false) [] (z a) (z (c+1)))=
      some (cfg (some (.restore false)) none [] (z a) (z (c+1))):=by simp [machine,cfg,owners,go,TM2.step,TM2.stepAux,z]
    have h₃:=restore false 0 a (c+1) none
    rw [show a+(c+1)=t by omega] at h₃
    have h₄:=drain false 0 t none
    have hh:=ticks_join (ticks_join (ticks_join (ticks_join hp (ticks_one h₁)) (ticks_one h₂)) h₃) h₄
    exact ⟨2*c+1+1+(c+1+1)+(0+3),by omega,by simpa [h,z] using hh⟩

end SharpSparseBases.Algorithm.Binary.UnaryThreshold
