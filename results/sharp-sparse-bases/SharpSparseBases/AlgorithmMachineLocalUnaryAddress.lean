module
public import SharpSparseBases.AlgorithmMachineStackLinker

/-! Physical unary dense-address step. The old accumulator is consumed, the
supplied dimension and actual coordinate digit are preserved, and every
new address token is physically emitted. The fixed-arity dense key is
obtained by repeated Horner steps; no preindexed address oracle. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LocalUnaryAddress
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | prefix | radix | digit | scratch | output deriving DecidableEq, Repr, Fintype
inductive Phase | outer | takeRadix | restoreRadix | takeDigit | restoreDigit | done deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def go (p:Phase):Stmt:=.goto fun _=>p
def get (k:Bank) (p:Stmt):Stmt:=.pop k (fun _ x=>x) p
def put (k:Bank) (p:Stmt):Stmt:=.push k (fun r=>r.getD false) p

def machine : Phase→Stmt
  | .outer=>get .prefix (.branch Option.isSome (go .takeRadix) (go .takeDigit))
  | .takeRadix=>get .radix (.branch Option.isSome (put .scratch (go .takeRadix)) (go .restoreRadix))
  | .restoreRadix=>get .scratch (.branch Option.isSome (put .radix (put .output (go .restoreRadix))) (go .outer))
  | .takeDigit=>get .digit (.branch Option.isSome (put .scratch (go .takeDigit)) (go .restoreDigit))
  | .restoreDigit=>get .scratch (.branch Option.isSome (put .digit (put .output (go .restoreDigit))) (go .done))
  | .done=>.halt

def owners (p a x temp out:List Bool):Bank→List Bool
  | .prefix=>p | .radix=>a | .digit=>x | .scratch=>temp | .output=>out

def cfg (q:Phase) (r:Reg) (p a x temp out:List Bool):Cfg:=
  ⟨some q,r,owners p a x temp out⟩

theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by cases p <;> decide

set_option linter.unusedSimpArgs false in
private theorem takeRadixStep (p a x temp out:List Bool) (z:Bool) (r:Reg):
    TM2.step machine (cfg .takeRadix r p (z::a) x temp out)=
      some (cfg .takeRadix (some z) p a x (z::temp) out):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl

private theorem takeRadixRun (p a x temp out:List Bool) (r:Reg):
    ∃z,Ticks (TM2.step machine) a.length (cfg .takeRadix r p a x temp out)
      (cfg .takeRadix z p [] x (a.reverse++temp) out):=by
  induction a generalizing r temp with
  | nil=>exact ⟨r,by simp;exact .nil _⟩
  | cons z a ih=>
    obtain ⟨q,hq⟩:=ih (z::temp) (some z)
    exact ⟨q,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (takeRadixStep p a x temp out z r) hq⟩

set_option linter.unusedSimpArgs false in
private theorem restoreRadixStep (p a x temp out:List Bool) (z:Bool) (r:Reg):
    TM2.step machine (cfg .restoreRadix r p a x (z::temp) out)=
      some (cfg .restoreRadix (some z) p (z::a) x temp (z::out)):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl

private theorem restoreRadixRun (p a x temp out:List Bool) (r:Reg):
    ∃z,Ticks (TM2.step machine) temp.length (cfg .restoreRadix r p a x temp out)
      (cfg .restoreRadix z p (temp.reverse++a) x [] (temp.reverse++out)) := by
  induction temp generalizing r a out with
  | nil=>exact ⟨r,by simp;exact .nil _⟩
  | cons z temp ih=>
    obtain ⟨q,hq⟩:=ih (z::a) (z::out) (some z)
    exact ⟨q,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (restoreRadixStep p a x temp out z r) hq⟩

theorem radix_copy_cycle (p a x out:List Bool) (r:Reg):
    Ticks (TM2.step machine) (2*a.length+2) (cfg .takeRadix r p a x [] out)
      (cfg .outer none p a x [] (a++out)) := by
  obtain ⟨r₁,h₁⟩:=takeRadixRun p a x [] out r
  simp only [List.append_nil] at h₁
  have h₂:TM2.step machine (cfg .takeRadix r₁ p [] x a.reverse out)=
      some (cfg .restoreRadix none p [] x a.reverse out):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go]
  obtain ⟨r₃,h₃⟩:=restoreRadixRun p [] x a.reverse out none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h₃
  have h₄:TM2.step machine (cfg .restoreRadix r₃ p a x [] (a++out))=
      some (cfg .outer none p a x [] (a++out)):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go]
  have ht:=ticks_join (ticks_join (ticks_join h₁ (ticks_one h₂)) h₃) (ticks_one h₄)
  convert ht using 1;omega

set_option linter.unusedSimpArgs false in
private theorem takeDigitStep (p a x temp out:List Bool) (z:Bool) (r:Reg):
    TM2.step machine (cfg .takeDigit r p a (z::x) temp out)=
      some (cfg .takeDigit (some z) p a x (z::temp) out):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl

private theorem takeDigitRun (p a x temp out:List Bool) (r:Reg):
    ∃z,Ticks (TM2.step machine) x.length (cfg .takeDigit r p a x temp out)
      (cfg .takeDigit z p a [] (x.reverse++temp) out):=by
  induction x generalizing r temp with
  | nil=>exact ⟨r,by simp;exact .nil _⟩
  | cons z x ih=>
    obtain ⟨q,hq⟩:=ih (z::temp) (some z)
    exact ⟨q,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (takeDigitStep p a x temp out z r) hq⟩

set_option linter.unusedSimpArgs false in
private theorem restoreDigitStep (p a x temp out:List Bool) (z:Bool) (r:Reg):
    TM2.step machine (cfg .restoreDigit r p a x (z::temp) out)=
      some (cfg .restoreDigit (some z) p a (z::x) temp (z::out)):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl

private theorem restoreDigitRun (p a x temp out:List Bool) (r:Reg):
    ∃z,Ticks (TM2.step machine) temp.length (cfg .restoreDigit r p a x temp out)
      (cfg .restoreDigit z p a (temp.reverse++x) [] (temp.reverse++out)) := by
  induction temp generalizing r x out with
  | nil=>exact ⟨r,by simp;exact .nil _⟩
  | cons z temp ih=>
    obtain ⟨q,hq⟩:=ih (z::x) (z::out) (some z)
    exact ⟨q,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (restoreDigitStep p a x temp out z r) hq⟩

theorem digit_copy_finish (p a x out:List Bool) (r:Reg):
    Ticks (TM2.step machine) (2*x.length+3) (cfg .takeDigit r p a x [] out)
      ⟨none,none,owners p a x [] (x++out)⟩ := by
  obtain ⟨r₁,h₁⟩:=takeDigitRun p a x [] out r
  simp only [List.append_nil] at h₁
  have h₂:TM2.step machine (cfg .takeDigit r₁ p a [] x.reverse out)=
      some (cfg .restoreDigit none p a [] x.reverse out):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go]
  obtain ⟨r₃,h₃⟩:=restoreDigitRun p a [] x.reverse out none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h₃
  have h₄:TM2.step machine (cfg .restoreDigit r₃ p a x [] (x++out))=
      some (cfg .done none p a x [] (x++out)):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go]
  have h₅:TM2.step machine (cfg .done none p a x [] (x++out))=some ⟨none,none,owners p a x [] (x++out)⟩:=rfl
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join h₁ (ticks_one h₂)) h₃) (ticks_one h₄)) (ticks_one h₅)
  convert ht using 1;omega

theorem outer_run (p a x out:List Bool) (r:Reg):
    ∃ z,Ticks (TM2.step machine) (p.length*(2*a.length+3)) (cfg .outer r p a x [] out)
      (cfg .outer z [] a x [] ((List.replicate p.length a).flatten++out)) := by
  induction p generalizing r out with
  | nil=>exact ⟨r,by simp;exact .nil _⟩
  | cons z p ih=>
    have h₁:TM2.step machine (cfg .outer r (z::p) a x [] out)=
        some (cfg .takeRadix (some z) p a x [] out):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,go]
      funext k;cases k <;> rfl
    have h₂:=radix_copy_cycle p a x out (some z)
    obtain ⟨u,hu⟩:=ih (a++out) none
    have he:(List.replicate p.length a).flatten++(a++out)=(List.replicate (z::p).length a).flatten++out:=by
      simp [List.replicate_succ',List.flatten_append,List.append_assoc]
    rw [he] at hu
    have ht:=ticks_join (ticks_join (ticks_one h₁) h₂) hu
    refine ⟨u,?_⟩
    convert ht using 1
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def tokens (n:ℕ):List Bool:=List.replicate n false

theorem unary_horner (p a x:ℕ) (out:List Bool) (r:Reg):
    Ticks (TM2.step machine) (p*(2*a+3)+2*x+4)
      (cfg .outer r (tokens p) (tokens a) (tokens x) [] out)
      ⟨none,none,owners [] (tokens a) (tokens x) [] (tokens (p*a+x)++out)⟩ := by
  obtain ⟨z,hz⟩:=outer_run (tokens p) (tokens a) (tokens x) out r
  have he:(List.replicate p (tokens a)).flatten=tokens (p*a):=by
    induction p with
    | zero=>simp [tokens]
    | succ p ih=>simp [List.replicate_succ,List.flatten_cons,tokens,Nat.succ_mul,Nat.add_comm]
  simp only [tokens,List.length_replicate] at hz
  change Ticks (TM2.step machine) (p*(2*a+3)) _ (cfg .outer z [] (tokens a) (tokens x) [] ((List.replicate p (tokens a)).flatten++out)) at hz
  rw [he] at hz
  have h₁:TM2.step machine (cfg .outer z [] (tokens a) (tokens x) [] (tokens (p*a)++out))=
      some (cfg .takeDigit none [] (tokens a) (tokens x) [] (tokens (p*a)++out)):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,go]
  have h₂:=digit_copy_finish [] (tokens a) (tokens x) (tokens (p*a)++out) none
  have ht:=ticks_join (ticks_join hz (ticks_one h₁)) h₂
  convert ht using 1
  · simp [tokens];omega
  · rfl
  · have heq:tokens (p*a+x)++out=tokens x++(tokens (p*a)++out):=by rw [←List.append_assoc]; congr 1; simp [tokens,Nat.add_comm]
    rw [heq]

end SharpSparseBases.Algorithm.Binary.LocalUnaryAddress
