module
public import SharpSparseBases.AlgorithmMachineReverseMove

/-! Paid physical append of a selected token to a persistent forward
prefix. The prefix is reversed into temporary storage, the actual
selected token is moved twice to the now-empty prefix owner, then the
old prefix is restored in front. No list concatenation in a transition. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PrefixAppend
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | prefix | token | temp | tokenRev deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | move (stage:Fin 4) (p:ReverseMove.Phase) | done deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register

def slot (stage:Fin 4):ReverseMove.Bank→Bank :=
  ![fun | .word=>.prefix | .out=>.temp,
    fun | .word=>.token | .out=>.tokenRev,
    fun | .word=>.tokenRev | .out=>.prefix,
    fun | .word=>.temp | .out=>.prefix] stage
def layout (stage:Fin 4):Layout ReverseMove.Alphabet Alphabet :=
  ⟨⟨slot stage,by intro a b h;fin_cases stage <;> cases a <;> cases b <;> first | rfl | cases h⟩,
    fun _=>Equiv.refl Bool⟩
def next (i:Fin 4) (_:Register):Phase :=
  if h:i.val+1<4 then .move ⟨i.val+1,h⟩ .move else .done
def machine : Phase→Stmt
  | .move i p=>relocate (layout i) (Phase.move i) (next i) (ReverseMove.machine p)
  | .done=>.halt
def owners (p t tmp rev:List Bool):∀ k:Bank,List (Alphabet k) :=
  fun | .prefix=>p | .token=>t | .temp=>tmp | .tokenRev=>rev
def cfg (q:Option Phase) (r:Register) (p t tmp rev:List Bool):Cfg:=⟨q,r,owners p t tmp rev⟩
def input (p t:List Bool) (r:Register):Cfg:=cfg (some (.move 0 .move)) r p t [] []
def output (p t:List Bool):Cfg:=cfg none none (p++t) [] [] []
theorem stack_calls (p:Phase):stackCalls (machine p)≤2:=by
  cases p with
  | move i p=>rw [machine,relocate_calls];exact ReverseMove.stack_calls p
  | done=>decide
theorem stage (i:Fin 4) (s:∀ k:Bank,List (Alphabet k)) (r:Register) :
    Ticks (TM2.step machine) ((s (slot i .word)).length+2)
      ⟨some (.move i .move),r,s⟩
      ⟨some (next i none),none,
        Function.update (Function.update s (slot i .word) []) (slot i .out)
          ((s (slot i .word)).reverse++s (slot i .out))⟩ := by
  let x:=s (slot i .word)
  let y:=s (slot i .out)
  have hrel:Related (layout i) (Phase.move i) (next i) (ReverseMove.cfg (some .move) r x y)
      ⟨some (.move i .move),r,s⟩:=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change (s (slot i k)).map id=_
    rw [List.map_id_fun]
    cases k <;> rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (layout i) (Phase.move i) (next i)
    ReverseMove.machine machine (fun _=>rfl) (ReverseMove.encoded x y r) hrel
  have hne:slot i .word≠slot i .out:=fun h=>by have he:ReverseMove.Bank.word=ReverseMove.Bank.out:=(layout i).slot.injective h;cases he
  have he:u=Function.update (Function.update s (slot i .word) []) (slot i .out) (x.reverse++y):=by
    funext k
    by_cases hw:k=slot i .word
    · subst k
      have h:=congrFun hp ReverseMove.Bank.word
      change (u (slot i .word)).map id=[] at h
      simp only [List.map_id_fun,id_eq] at h
      rw [Function.update_of_ne hne,Function.update_self]
      exact h
    · by_cases ho:k=slot i .out
      · subst k
        have h:=congrFun hp ReverseMove.Bank.out
        change (u (slot i .out)).map id=x.reverse++y at h
        simp only [List.map_id_fun,id_eq] at h
        rw [Function.update_self]
        exact h
      · rw [Function.update_of_ne ho,Function.update_of_ne hw]
        exact hf k (by intro a;cases a <;> assumption)
  rw [he] at hu
  exact hu
theorem encoded (p t:List Bool) (r:Register):
    Ticks (TM2.step machine) (2*p.length+2*t.length+9) (input p t r) (output p t) := by
  have h₁:=stage 0 (owners p t [] []) r
  have h₂:=stage 1 (owners [] t p.reverse []) none
  have h₃:=stage 2 (owners [] [] p.reverse t.reverse) none
  have h₄:=stage 3 (owners t [] p.reverse []) none
  have he₁:Function.update (Function.update (owners p t [] []) (slot 0 .word) []) (slot 0 .out)
      (((owners p t [] []) (slot 0 .word)).reverse++owners p t [] [] (slot 0 .out))=owners [] t (p.reverse++[]) []:=by funext k;cases k <;> rfl
  rw [he₁] at h₁
  change Ticks (TM2.step machine) (p.length+2) (input p t r)
    (cfg (some (.move 1 .move)) none [] t (p.reverse++[]) []) at h₁
  simp only [List.append_nil] at h₁
  have he₂:Function.update (Function.update (owners [] t p.reverse []) (slot 1 .word) []) (slot 1 .out)
      (((owners [] t p.reverse []) (slot 1 .word)).reverse++owners [] t p.reverse [] (slot 1 .out))=owners [] [] p.reverse (t.reverse++[]):=by funext k;cases k <;> rfl
  rw [he₂] at h₂
  change Ticks (TM2.step machine) (t.length+2) (cfg (some (.move 1 .move)) none [] t p.reverse [])
    (cfg (some (.move 2 .move)) none [] [] p.reverse (t.reverse++[])) at h₂
  simp only [List.append_nil] at h₂
  have he₃:Function.update (Function.update (owners [] [] p.reverse t.reverse) (slot 2 .word) []) (slot 2 .out)
      (((owners [] [] p.reverse t.reverse) (slot 2 .word)).reverse++owners [] [] p.reverse t.reverse (slot 2 .out))=owners (t.reverse.reverse++[]) [] p.reverse []:=by funext k;cases k <;> rfl
  rw [he₃] at h₃
  change Ticks (TM2.step machine) (t.reverse.length+2) (cfg (some (.move 2 .move)) none [] [] p.reverse t.reverse)
    (cfg (some (.move 3 .move)) none (t.reverse.reverse++[]) [] p.reverse []) at h₃
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at h₃
  have he₄:Function.update (Function.update (owners t [] p.reverse []) (slot 3 .word) []) (slot 3 .out)
      (((owners t [] p.reverse []) (slot 3 .word)).reverse++owners t [] p.reverse [] (slot 3 .out))=owners (p.reverse.reverse++t) [] [] []:=by funext k;cases k <;> rfl
  rw [he₄] at h₄
  change Ticks (TM2.step machine) (p.reverse.length+2) (cfg (some (.move 3 .move)) none t [] p.reverse [])
    (cfg (some .done) none (p.reverse.reverse++t) [] [] []) at h₄
  simp only [List.reverse_reverse,List.length_reverse] at h₄
  have h₅:TM2.step machine (cfg (some .done) none (p++t) [] [] [])=some (output p t):=rfl
  have h:=ticks_join (ticks_join (ticks_join (ticks_join h₁ h₂) h₃) h₄) (ticks_one h₅)
  convert h using 1; omega
end SharpSparseBases.Algorithm.Binary.PrefixAppend
