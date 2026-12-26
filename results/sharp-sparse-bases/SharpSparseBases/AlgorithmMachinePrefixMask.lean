module
public import SharpSparseBases.AlgorithmMachinePrefixRankAppend
public import SharpSparseBases.AlgorithmMachineMaskRankSet

/-! Actual selected prefix to last-label membership bitmap. Every unary
rank in the original forward prefix is parsed and physically sets one
existing Boolean position; repeated columns simply re-set true. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PrefixMask
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | prefixWire | set (b:MaskRankSet.Bank) deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | next | index | set (p:MaskRankSet.Phase) | done | error deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def layout:Layout MaskRankSet.Alphabet Alphabet:=⟨⟨Bank.set,fun _ _ h=>Bank.set.inj h⟩,fun _=>Equiv.refl Bool⟩
def go (p:Phase):Stmt:=.goto fun _=>p
def machine:Phase→Stmt
  | .next=>.pop .prefixWire (fun _ x=>x) (.goto fun | some true=>.index | some false=>.done | none=>.error)
  | .index=>.pop .prefixWire (fun _ x=>x) (.branch (fun x=>x=some false)
      (.push (.set .index) (fun _=>false) (go .index))
      (.goto fun | some true=>.set .index | _=>.error))
  | .set p=>relocate layout Phase.set (fun _=>.next) (MaskRankSet.machine p)
  | .done | .error=>.halt
abbrev rankMachine := machine

def owners (wire i mask saved:List Bool):∀ k:Bank,List (Alphabet k)
  | .prefixWire=>wire | .set b=>MaskRankSet.owners i mask saved b
def cfg (p:Option Phase) (r:Register) (wire i mask saved:List Bool):Cfg:=⟨p,r,owners wire i mask saved⟩
def input (pre:List ℕ) (N:ℕ):Cfg:=cfg (some .next) none (PrefixRankAppend.wire pre) [] (List.replicate N false) []
def output (mask:List Bool):Cfg:=cfg none (some false) [] [] mask []
def writeRanks (mask:List Bool) (pre:List ℕ):List Bool:=pre.foldl (fun m j=>m.set j true) mask

theorem stack_calls (p:Phase):stackCalls (rankMachine p)≤2:=by
  cases p with
  | set p=>
    change stackCalls (relocate layout Phase.set (fun _=>.next) (MaskRankSet.machine p))≤2
    rw [relocate_calls]
    exact MaskRankSet.stack_calls p
  | _=>decide
set_option linter.unusedSimpArgs false in
theorem parse_rank (j saved:ℕ) (wire mask:List Bool) (r:Register):
    Ticks (TM2.step rankMachine) (j+1) (cfg (some .index) r (List.replicate j false++true::wire) (List.replicate saved false) mask [])
      (cfg (some (.set .index)) (some true) wire (List.replicate (saved+j) false) mask []) := by
  induction j generalizing saved r with
  | zero=>
    exact ticks_one (by
      simp [rankMachine,machine,cfg,owners,MaskRankSet.owners,TM2.step,TM2.stepAux,go,Function.update]
      funext k;cases k <;> rfl)
  | succ j ih=>
    have h:TM2.step rankMachine (cfg (some .index) r (false::(List.replicate j false++true::wire)) (List.replicate saved false) mask [])=
      some (cfg (some .index) (some false) (List.replicate j false++true::wire) (List.replicate (saved+1) false) mask []):=by
      simp [rankMachine,machine,cfg,owners,MaskRankSet.owners,TM2.step,TM2.stepAux,go,Function.update,List.replicate_succ]
      funext k;cases k with
      | prefixWire=>rfl
      | set k=>cases k <;> rfl
    simpa [List.replicate_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Ticks.cons h (ih (saved+1) (some false))
theorem set_rank (j:ℕ) (wire mask:List Bool) (hj:j<mask.length):
    Ticks (TM2.step rankMachine) (3*j+4)
      (cfg (some (.set .index)) (some true) wire (List.replicate j false) mask [])
      (cfg (some .next) none wire [] (mask.set j true) []) := by
  have hr:Related layout Phase.set (fun _=>.next) (MaskRankSet.cfg (some .index) (some true) (List.replicate j false) mask [])
      (cfg (some (.set .index)) (some true) wire (List.replicate j false) mask []) := by
    refine ⟨rfl,rfl,?_⟩;funext k
    change List.map id _=MaskRankSet.owners (List.replicate j false) mask [] k
    simp only [List.map_id_fun,id_eq]
    cases k <;> rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next layout Phase.set (fun _=>.next)
    MaskRankSet.machine rankMachine (fun _=>rfl) (MaskRankSet.encoded mask j hj (some true)) hr
  have he:u=owners wire [] (mask.set j true) []:=by
    funext k
    cases k with
    | prefixWire=>exact hf _ (by intro b e;cases e)
    | set k=>
      have h:=congrFun hp k
      change (u (.set k)).map id=MaskRankSet.owners [] (mask.set j true) [] k at h
      simp only [List.map_id_fun,id_eq] at h
      exact h
  rw [he] at hu
  exact hu

set_option linter.unusedSimpArgs false in
theorem scan (pre:List ℕ) (mask:List Bool) (r:Register) (h:∀ j∈pre,j<mask.length):
    Ticks (TM2.step rankMachine) ((pre.map (fun j=>4*j+6)).sum+2)
      (cfg (some .next) r (PrefixRankAppend.wire pre) [] mask []) (output (writeRanks mask pre)) := by
  induction pre generalizing mask r with
  | nil=>
    have h₁:TM2.step rankMachine (cfg (some .next) r [false] [] mask [])=
      some (cfg (some .done) (some false) [] [] mask []):=by
        simp [rankMachine,machine,cfg,owners,TM2.step,TM2.stepAux,Function.update]
        funext k;cases k <;> rfl
    exact Ticks.cons h₁ (ticks_one (by rfl))
  | cons j pre ih=>
    let wire:=PrefixRankAppend.wire pre
    have h₁:TM2.step rankMachine (cfg (some .next) r (true::(List.replicate j false++true::wire)) [] mask [])=
      some (cfg (some .index) (some true) (List.replicate j false++true::wire) [] mask []):=by
        simp [rankMachine,machine,cfg,owners,TM2.step,TM2.stepAux,Function.update]
        funext k;cases k <;> rfl
    have h₂:=parse_rank j 0 wire mask (some true)
    simp only [Nat.zero_add,List.replicate_zero] at h₂
    have h₃:=set_rank j wire mask (h j (by simp))
    have h₄:=ih (mask.set j true) none (by
      intro k hk;rw [List.length_set];exact h k (by simp [hk]))
    have hh:=ticks_join (ticks_join (ticks_join (ticks_one h₁) h₂) h₃) h₄
    have hw:PrefixRankAppend.wire (j::pre)=true::(List.replicate j false++true::wire):=by
      simp [PrefixRankAppend.wire,Recount.addrWire,wire,List.append_assoc]
    rw [hw]
    change Ticks (TM2.step rankMachine) _ _ (output (writeRanks (mask.set j true) pre))
    convert hh using 1
    simp;omega
theorem encoded (pre:List ℕ) (N:ℕ) (h:∀ j∈pre,j<N):
    Ticks (TM2.step rankMachine) ((pre.map (fun j=>4*j+6)).sum+2) (input pre N)
      (output (writeRanks (List.replicate N false) pre)) :=
  scan pre _ none (by simpa using h)

end SharpSparseBases.Algorithm.Binary.PrefixMask
