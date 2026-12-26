module
public import SharpSparseBases.AlgorithmMachinePrefixAppend
public import SharpSparseBases.AlgorithmMachineRecount

/-! Actual append of one selected unary rank to the shared original
prefix wire. The old final sentinel is physically removed, the real
token becomes a marked rank record, and the old prefix is restored
in front. Exact source Recount.addrWire order. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PrefixRankAppend
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | pre | rank | temp deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | reverse (p:ReverseMove.Phase) | marker | seed | rank (p:ReverseMove.Phase)
  | beginRecord | restore (p:ReverseMove.Phase) | done | error
deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def moveSlot (which:Fin 3):ReverseMove.Bank→Bank :=
  ![fun | .word=>.pre | .out=>.temp,
    fun | .word=>.rank | .out=>.pre,
    fun | .word=>.temp | .out=>.pre] which
def layout (which:Fin 3):Layout ReverseMove.Alphabet Alphabet :=
  ⟨⟨moveSlot which,by intro a b h;fin_cases which <;> cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def go (p:Phase):Stmt:=.goto fun _=>p
def machine :Phase→Stmt
  | .reverse p=>relocate (layout 0) Phase.reverse (fun _=>.marker) (ReverseMove.machine p)
  | .marker=>.pop .temp (fun _ x=>x) (.goto fun | some false=>.seed | _=>.error)
  | .seed=>.push .pre (fun _=>false) (.push .pre (fun _=>true) (go (.rank .move)))
  | .rank p=>relocate (layout 1) Phase.rank (fun _=>.beginRecord) (ReverseMove.machine p)
  | .beginRecord=>.push .pre (fun _=>true) (go (.restore .move))
  | .restore p=>relocate (layout 2) Phase.restore (fun _=>.done) (ReverseMove.machine p)
  | .done | .error=>.halt
def owners (p r tmp:List Bool):∀ k:Bank,List (Alphabet k):=fun | .pre=>p | .rank=>r | .temp=>tmp
def cfg (q:Option Phase) (v:Register) (p r tmp:List Bool):Cfg:=⟨q,v,owners p r tmp⟩
def wire (pre:List ℕ):List Bool:=pre.flatMap Recount.addrWire++[false]
def input (pre:List ℕ) (j:ℕ) (r:Register):Cfg:=cfg (some (.reverse .move)) r (wire pre) (List.replicate j false) []
def output (pre:List ℕ):Cfg:=cfg none none (wire pre) [] []
theorem stack_calls (p:Phase):stackCalls (machine p)≤2:=by
  cases p with
  | reverse p=>rw [machine,relocate_calls];exact ReverseMove.stack_calls p
  | rank p=>rw [machine,relocate_calls];exact ReverseMove.stack_calls p
  | restore p=>rw [machine,relocate_calls];exact ReverseMove.stack_calls p
  | _=>decide
private theorem reverse_stage (p token:List Bool) (r:Register):
    Ticks (TM2.step machine) (p.length+2) (cfg (some (.reverse .move)) r p token [])
      (cfg (some .marker) none [] token p.reverse) := by
  have hrel:Related (layout 0) Phase.reverse (fun _=>.marker) (ReverseMove.cfg (some .move) r p [])
      (cfg (some (.reverse .move)) r p token []) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change List.map id _=ReverseMove.owners p [] k
    simp only [List.map_id_fun,id_eq]
    cases k <;> rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (layout 0) Phase.reverse (fun _=>.marker)
    ReverseMove.machine machine (fun _=>rfl) (ReverseMove.encoded p [] r) hrel
  have he:u=owners [] token p.reverse:=by
    funext k
    cases k with
    | pre=>
      have h:=congrFun hp ReverseMove.Bank.word
      change (u .pre).map id=[] at h
      simpa only [List.map_id_fun,id_eq,List.append_nil,owners] using h
    | temp=>
      have h:=congrFun hp ReverseMove.Bank.out
      change (u .temp).map id=p.reverse++[] at h
      simpa only [List.map_id_fun,id_eq,List.append_nil,owners] using h
    | rank=>exact hf _ (by intro j;cases j <;> decide)
  rw [he] at hu
  exact hu
private theorem rank_stage (token tmp:List Bool) (r:Register):
    Ticks (TM2.step machine) (token.length+2) (cfg (some (.rank .move)) r [true,false] token tmp)
      (cfg (some .beginRecord) none (token.reverse++[true,false]) [] tmp) := by
  have hrel:Related (layout 1) Phase.rank (fun _=>.beginRecord) (ReverseMove.cfg (some .move) r token [true,false])
      (cfg (some (.rank .move)) r [true,false] token tmp) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change List.map id _=ReverseMove.owners token [true,false] k
    simp only [List.map_id_fun,id_eq]
    cases k <;> rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (layout 1) Phase.rank (fun _=>.beginRecord)
    ReverseMove.machine machine (fun _=>rfl) (ReverseMove.encoded token [true,false] r) hrel
  have he:u=owners (token.reverse++[true,false]) [] tmp:=by
    funext k
    cases k with
    | rank=>
      have h:=congrFun hp ReverseMove.Bank.word
      change (u .rank).map id=[] at h
      simpa only [List.map_id_fun,id_eq,List.append_nil,owners] using h
    | pre=>
      have h:=congrFun hp ReverseMove.Bank.out
      change (u .pre).map id=token.reverse++[true,false] at h
      simpa only [List.map_id_fun,id_eq,List.append_nil,owners] using h
    | temp=>exact hf _ (by intro j;cases j <;> decide)
  rw [he] at hu
  exact hu
private theorem restore_stage (tmp p:List Bool) (r:Register):
    Ticks (TM2.step machine) (tmp.length+2) (cfg (some (.restore .move)) r p [] tmp)
      (cfg (some .done) none (tmp.reverse++p) [] []) := by
  have hrel:Related (layout 2) Phase.restore (fun _=>.done) (ReverseMove.cfg (some .move) r tmp p)
      (cfg (some (.restore .move)) r p [] tmp) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change List.map id _=ReverseMove.owners tmp p k
    simp only [List.map_id_fun,id_eq]
    cases k <;> rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (layout 2) Phase.restore (fun _=>.done)
    ReverseMove.machine machine (fun _=>rfl) (ReverseMove.encoded tmp p r) hrel
  have he:u=owners (tmp.reverse++p) [] []:=by
    funext k
    cases k with
    | temp=>
      have h:=congrFun hp ReverseMove.Bank.word
      change (u .temp).map id=[] at h
      simpa only [List.map_id_fun,id_eq,List.append_nil,owners] using h
    | pre=>
      have h:=congrFun hp ReverseMove.Bank.out
      change (u .pre).map id=tmp.reverse++p at h
      simpa only [List.map_id_fun,id_eq,List.append_nil,owners] using h
    | rank=>exact hf _ (by intro j;cases j <;> decide)
  rw [he] at hu
  exact hu
theorem encoded (pre:List ℕ) (j:ℕ) (r:Register):
    Ticks (TM2.step machine) (2*(wire pre).length+j+9) (input pre j r) (output (pre++[j])) := by
  let p:=pre.flatMap Recount.addrWire
  let t:=List.replicate j false
  have h₁:=reverse_stage (p++[false]) t r
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append] at h₁
  have h₂:TM2.step machine (cfg (some .marker) none [] t (false::p.reverse))=
    some (cfg (some .seed) (some false) [] t p.reverse):=by
      simp [machine,cfg,owners,TM2.step,TM2.stepAux]
      funext k;cases k <;> rfl
  have h₃:TM2.step machine (cfg (some .seed) (some false) [] t p.reverse)=
    some (cfg (some (.rank .move)) (some false) [true,false] t p.reverse):=by
      simp [machine,cfg,owners,TM2.step,TM2.stepAux,Function.update,go]
      funext k;cases k <;> rfl
  have h₄:=rank_stage t p.reverse (some false)
  have ht:t.reverse=t:=List.reverse_replicate
  rw [ht] at h₄
  have h₅:TM2.step machine (cfg (some .beginRecord) none (t++[true,false]) [] p.reverse)=
    some (cfg (some (.restore .move)) none (true::(t++[true,false])) [] p.reverse):=by
      simp [machine,cfg,owners,TM2.step,TM2.stepAux,go]
      funext k;cases k <;> rfl
  have h₆:=restore_stage p.reverse (true::(t++[true,false])) none
  simp only [List.reverse_reverse,List.length_reverse] at h₆
  have he:p++true::(t++[true,false])=wire (pre++[j]):=by
    simp [wire,p,t,Recount.addrWire,List.append_assoc]
  rw [he] at h₆
  have h₇:TM2.step machine (cfg (some .done) none (wire (pre++[j])) [] [])=some (output (pre++[j])):=rfl
  have hall:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h₁ (ticks_one h₂)) (ticks_one h₃)) h₄) (ticks_one h₅)) h₆) (ticks_one h₇)
  change Ticks (TM2.step machine) _ (input pre j r) _ at hall
  convert hall using 1
  simp [wire,p,t];omega

end SharpSparseBases.Algorithm.Binary.PrefixRankAppend
