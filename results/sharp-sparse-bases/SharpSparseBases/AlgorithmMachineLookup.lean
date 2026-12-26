module
public import SharpSparseBases.AlgorithmMachineProductTape

/-! # Physical contiguous-word lookup in a sequential coefficient row

A unary skip bank and a unary width bank address a contiguous word in
the actual flat bit row. All skipped and selected bits move into a
scratch stack and back; selected bits are also physically copied.
No indexing, copying or list replacement is charged as one action. -/

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RowLookup
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

inductive Bank | data | skip | width | work | reversed | out
deriving DecidableEq, Repr, Fintype
inductive Phase | seek | capture | restore | emit | done | error
deriving DecidableEq, Repr, Fintype, Inhabited

abbrev Alphabet : Bank→Type := fun _ => Bool
abbrev Register := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def go (p : Phase) : Stmt := .goto fun _ => p
def get (b : Bank) (p : Stmt) : Stmt := .pop b (fun _ x => x) p
def push (b : Bank) (p : Stmt) : Stmt := .push b (fun x => x.getD false) p

/-- Each controller instruction executes the actual indicated stack accesses. -/
def machine : Phase→Stmt
  | .seek => get .skip (.branch Option.isSome
      (get .data (.branch Option.isSome (push .work (go .seek)) (go .error)))
      (go .capture))
  | .capture => get .width (.branch Option.isSome
      (get .data (.branch Option.isSome (push .work (push .reversed (go .capture))) (go .error)))
      (go .restore))
  | .restore => get .work (.branch Option.isSome (push .data (go .restore)) (go .emit))
  | .emit => get .reversed (.branch Option.isSome (push .out (go .emit)) (go .done))
  | .done | .error => .halt

def owners (data skip width work reversed out : List Bool) : ∀ b : Bank,List (Alphabet b)
  | .data => data | .skip => skip | .width => width | .work => work
  | .reversed => reversed | .out => out

def cfg (p : Option Phase) (r : Register) (data skip width work reversed out : List Bool) : Cfg :=
  ⟨p,r,owners data skip width work reversed out⟩

def tokens (n : ℕ) : List Bool := List.replicate n false

theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by cases p <;> decide

set_option linter.unusedSimpArgs false in
private theorem seekStep (a : Bool) (data sk w work rev out : List Bool) (r : Register) :
    TM2.step machine (cfg (some .seek) r (a::data) (false::sk) w work rev out) =
      some (cfg (some .seek) (some a) data sk w (a::work) rev out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,push,go,Function.update]
  funext b
  cases b <;> rfl

set_option linter.unusedSimpArgs false in
private theorem seekEnd (data w work rev out : List Bool) (r : Register) :
    TM2.step machine (cfg (some .seek) r data [] w work rev out) =
      some (cfg (some .capture) none data [] w work rev out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,push,go,Function.update]

set_option linter.unusedSimpArgs false in
private theorem captureStep (a : Bool) (data w work rev out : List Bool) (r : Register) :
    TM2.step machine (cfg (some .capture) r (a::data) [] (false::w) work rev out) =
      some (cfg (some .capture) (some a) data [] w (a::work) (a::rev) out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,push,go,Function.update]
  funext b
  cases b <;> rfl

set_option linter.unusedSimpArgs false in
private theorem captureEnd (data work rev out : List Bool) (r : Register) :
    TM2.step machine (cfg (some .capture) r data [] [] work rev out) =
      some (cfg (some .restore) none data [] [] work rev out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,push,go,Function.update]

set_option linter.unusedSimpArgs false in
private theorem restoreStep (a : Bool) (data work rev out : List Bool) (r : Register) :
    TM2.step machine (cfg (some .restore) r data [] [] (a::work) rev out) =
      some (cfg (some .restore) (some a) (a::data) [] [] work rev out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,push,go,Function.update]
  funext b
  cases b <;> rfl

set_option linter.unusedSimpArgs false in
private theorem restoreEnd (data rev out : List Bool) (r : Register) :
    TM2.step machine (cfg (some .restore) r data [] [] [] rev out) =
      some (cfg (some .emit) none data [] [] [] rev out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,push,go,Function.update]

set_option linter.unusedSimpArgs false in
private theorem emitStep (a : Bool) (data rev out : List Bool) (r : Register) :
    TM2.step machine (cfg (some .emit) r data [] [] [] (a::rev) out) =
      some (cfg (some .emit) (some a) data [] [] [] rev (a::out)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,push,go,Function.update]
  funext b
  cases b <;> rfl

set_option linter.unusedSimpArgs false in
private theorem emitEnd (data out : List Bool) (r : Register) :
    TM2.step machine (cfg (some .emit) r data [] [] [] [] out) =
      some (cfg (some .done) none data [] [] [] [] out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,push,go,Function.update]

set_option linter.unusedSimpArgs false in
private theorem haltStep (data out : List Bool) (r : Register) :
    TM2.step machine (cfg (some .done) r data [] [] [] [] out) =
      some (cfg none r data [] [] [] [] out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,push,go,Function.update]

theorem seekRun (pre data sk w work rev out : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) pre.length
      (cfg (some .seek) r (pre++data) (tokens pre.length++sk) w work rev out)
      (cfg (some .seek) r' data sk w (pre.reverse++work) rev out) := by
  induction pre generalizing r work with
  | nil => exact ⟨r,.nil _⟩
  | cons a pre ih =>
    obtain ⟨r',ht⟩ := ih (a::work) (some a)
    refine ⟨r',?_⟩
    have h := Ticks.cons (seekStep a (pre++data) (tokens pre.length++sk) w work rev out r) ht
    simpa [tokens,List.replicate_succ,List.reverse_cons,List.append_assoc] using h

theorem captureRun (word tail work rev out : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) word.length
      (cfg (some .capture) r (word++tail) [] (tokens word.length) work rev out)
      (cfg (some .capture) r' tail [] [] (word.reverse++work) (word.reverse++rev) out) := by
  induction word generalizing r work rev with
  | nil => exact ⟨r,.nil _⟩
  | cons a word ih =>
    obtain ⟨r',ht⟩ := ih (a::work) (a::rev) (some a)
    refine ⟨r',?_⟩
    have h := Ticks.cons (captureStep a (word++tail) (tokens word.length) work rev out r) ht
    simpa [tokens,List.replicate_succ,List.reverse_cons,List.append_assoc] using h

theorem restoreRun (work data rev out : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) work.length
      (cfg (some .restore) r data [] [] work rev out)
      (cfg (some .restore) r' (work.reverse++data) [] [] [] rev out) := by
  induction work generalizing data r with
  | nil => exact ⟨r,.nil _⟩
  | cons a work ih =>
    obtain ⟨r',ht⟩ := ih (a::data) (some a)
    exact ⟨r',by
      have h := Ticks.cons (restoreStep a data work rev out r) ht
      simpa [List.reverse_cons,List.append_assoc] using h⟩

theorem emitRun (rev data out : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) rev.length
      (cfg (some .emit) r data [] [] [] rev out)
      (cfg (some .emit) r' data [] [] [] [] (rev.reverse++out)) := by
  induction rev generalizing out r with
  | nil => exact ⟨r,.nil _⟩
  | cons a rev ih =>
    obtain ⟨r',ht⟩ := ih (a::out) (some a)
    exact ⟨r',by
      have h := Ticks.cons (emitStep a data rev out r) ht
      simpa [List.reverse_cons,List.append_assoc] using h⟩

/-- Actual physical lookup, with all source row bits restored and the
selected word in the output owner. The index and width inputs are spent. -/
theorem lookup_run (pre word tail : List Bool) :
    Ticks (TM2.step machine) (2*pre.length+3*word.length+5)
      (cfg (some .seek) none (pre++word++tail) (tokens pre.length) (tokens word.length) [] [] [])
      (cfg none none (pre++word++tail) [] [] [] [] word) := by
  obtain ⟨r₁,h₁⟩ := seekRun pre (word++tail) [] (tokens word.length) [] [] [] none
  simp only [List.append_nil] at h₁
  have h₂ := ticks_one (seekEnd (word++tail) (tokens word.length) pre.reverse [] [] r₁)
  obtain ⟨r₃,h₃⟩ := captureRun word tail pre.reverse [] [] none
  simp only [List.append_nil] at h₃
  have h₄ := ticks_one (captureEnd tail (word.reverse++pre.reverse) word.reverse [] r₃)
  obtain ⟨r₅,h₅⟩ := restoreRun (word.reverse++pre.reverse) tail word.reverse [] none
  simp only [List.reverse_append,List.reverse_reverse,List.length_append,List.length_reverse] at h₅
  have h₆ := ticks_one (restoreEnd ((pre++word)++tail) word.reverse [] r₅)
  obtain ⟨r₇,h₇⟩ := emitRun word.reverse ((pre++word)++tail) [] none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h₇
  have h₈ := ticks_one (emitEnd ((pre++word)++tail) word r₇)
  have h₉ := ticks_one (haltStep ((pre++word)++tail) word none)
  have h := ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join
    (ticks_join (ticks_join h₁ h₂) h₃) h₄) h₅) h₆) h₇) h₈) h₉
  rw [show 2*pre.length+3*word.length+5 = pre.length+1+word.length+1+(word.length+pre.length)+1+word.length+1+1 by omega]
  simpa only [List.append_assoc] using h

end SharpSparseBases.Algorithm.Binary.RowLookup
