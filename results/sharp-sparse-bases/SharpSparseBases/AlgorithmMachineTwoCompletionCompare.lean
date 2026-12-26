module
public import SharpSparseBases.AlgorithmMachineResidualUnary
public import SharpSparseBases.AlgorithmMachineReverseMove
public import SharpSparseBases.AlgorithmMachineCompactCopy

/-! Actual comparison of two direct unit-cost completion masks.
Compute both literal popcounts, consume unary counts in lockstep, and
copy the earlier mask on a tie. First record chooses new mask using
the actual validity flag. No supplied score, no host update. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoCompletionCompare
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | mask (new:Bool) | count (new:Bool) | rev | word | work | flag | valid | output | copyWork deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | count (new:Bool) (p:ResidualUnary.Phase) | compare | drain (new:Bool) (winner:Bool)
  | choose (cheaper:Bool) | copy (winner:Bool) (p:CompactCopy.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def countSlot (new:Bool):ResidualUnary.Bank→Bank
  | .mask=>.mask new | .count=>.count new | .rev=>.rev | .word=>.word | .work=>.work | .flag=>.flag
def countLayout (new:Bool):Layout ResidualUnary.Alphabet Alphabet:=
  ⟨⟨countSlot new,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def copySlot (win:Bool):CompactCopy.Bank→Bank
  | .source=>.mask win | .work=>.copyWork | .out=>.output
def copyLayout (win:Bool):Layout CompactCopy.Alphabet Alphabet:=
  ⟨⟨copySlot win,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def afterCount (new:Bool):Phase:=if new then .compare else .count true (.read false)
def go (p:Phase):Stmt:=.goto fun _=>p
def machine:Phase→Stmt
  | .count new p=>relocate (countLayout new) (Phase.count new) (fun _=>afterCount new) (ResidualUnary.machine p)
  | .compare=>.pop (.count false) (fun _ b=>b)
      (.branch Option.isSome
        (.pop (.count true) (fun _ b=>b) (.branch Option.isSome (go .compare) (go (.drain false true))))
        (.pop (.count true) (fun _ b=>b) (.branch Option.isSome (go (.drain true false)) (go (.choose false)))))
  | .drain new win=>.pop (.count new) (fun _ b=>b) (.branch Option.isSome (go (.drain new win)) (go (.choose win)))
  | .choose cheaper=>.pop .valid (fun _ b=>b)
      (.goto fun b=>.copy (cheaper || !(b.getD false)) .take)
  | .copy win p=>relocate (copyLayout win) (Phase.copy win) (fun _=>.done) (CompactCopy.machine p)
  | .done=>.halt
def owners (old new cOld cNew flag out:List Bool):Bank→List Bool
  | .mask false=>old | .mask true=>new | .count false=>cOld | .count true=>cNew
  | .valid=>flag | .output=>out | _=>[]
def cfg (q:Option Phase) (r:Register) (old new cOld cNew flag out:List Bool):Cfg:=
  ⟨q,r,owners old new cOld cNew flag out⟩
theorem calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | count new p=>rw [machine,relocate_calls];exact ResidualUnary.stack_calls p
  | copy win p=>rw [machine,relocate_calls];exact CompactCopy.stack_calls p
  | drain sel win=>cases sel <;> cases win <;> decide
  | choose cheaper=>cases cheaper <;> decide
  | _=>decide
theorem stage {K Λ:Type} [DecidableEq K]
    (L:Layout (fun _:K=>Bool) Alphabet) (tag:Λ→Phase) (next:Phase)
    (child:Λ→TM2.Stmt (fun _:K=>Bool) Λ Register)
    (hcode:∀ q,machine (tag q)=relocate L tag (fun _=>next) (child q))
    {n:ℕ} {a:TM2.Cfg (fun _:K=>Bool) Λ Register} {s:K→List Bool}
    {b:Cfg} {o:Bank→List Bool}
    (h:Ticks (TM2.step child) n a ⟨none,none,s⟩)
    (hb:Related L tag (fun _=>next) a b)
    (ho:project L o=s)
    (hf:∀ j,(∀ k,j≠L.slot k) → o j=b.stk j):
    Ticks (TM2.step machine) n b ⟨some next,none,o⟩:=by
  obtain ⟨u,hu,hp,huf⟩:=halt_to_next L tag (fun _=>next) child machine hcode h hb
  have he:u=o:=by
    funext j;by_cases hj:∃ k,j=L.slot k
    · obtain ⟨k,rfl⟩:=hj
      have h1:=congrFun hp k
      have h2:=congrFun ho k
      rw [←h2] at h1
      have hh:=congrArg (List.map (L.symbols k)) h1
      simpa [project,List.map_map,Function.comp_def] using hh
    · rw [huf j (fun k e=>hj ⟨k,e⟩),hf j (fun k e=>hj ⟨k,e⟩)]
  subst u;exact hu
end SharpSparseBases.Algorithm.Binary.TwoCompletionCompare
