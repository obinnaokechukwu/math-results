module
public import SharpSparseBases.AlgorithmMachineMulAddFrame
public import SharpSparseBases.AlgorithmMachineReverseMove
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridWordMulAdd
open Turing ConditionalTM2 StackLinker CountedStackCompiler
abbrev Bank:=MulAdd.Bank⊕Unit
inductive Phase | rev (p:ReverseMove.Phase) | calcWord (p:MulAdd.Phase) | done
deriving DecidableEq,Repr
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def revSlot:ReverseMove.Bank→Bank
  | .word=>.inr ()
  | .out=>.inl (.mul .multiplier)
def revLayout:Layout ReverseMove.Alphabet Alphabet:=
  ⟨⟨revSlot,by intro k l h;cases k <;> cases l <;> simp_all [revSlot]⟩,fun _=>Equiv.refl Bool⟩
def calcLayout:Layout MulAdd.Alphabet Alphabet:=⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def startCalc:MulAdd.Phase:=.mul (.initRead,.done)
def machine:Phase→Stmt
  | .rev p=>relocate revLayout .rev (fun _=>.calcWord startCalc) (ReverseMove.machine p)
  | .calcWord p=>relocate calcLayout .calcWord (fun _=>.done) (MulAdd.machine p)
  | .done=>.halt
def owners (old:MulAdd.Bank→List Bool) (source:List Bool):Bank→List Bool
  | .inl k=>old k
  | .inr _=>source
def cfg (q:Option Phase) (r:Reg) (old:MulAdd.Bank→List Bool) (source:List Bool):Cfg:=⟨q,r,owners old source⟩
def initialOwners (w x y a:ℕ):MulAdd.Bank→List Bool:=
  Function.update (MulAdd.input w x y a).stk (.mul .multiplier) []
def input (w x y a:ℕ):Cfg:=cfg (some (.rev .move)) none (initialOwners w x y a) (bits w x)

theorem reverse_run (w x y a:ℕ):
    Ticks (TM2.step machine) (w+2) (input w x y a)
      (cfg (some (.calcWord startCalc)) none (MulAdd.input w x y a).stk []) :=by
  have hc:=ReverseMove.encoded (bits w x) [] none
  simp only [bits_length,List.append_nil] at hc
  have hb:Related revLayout .rev (fun _=>.calcWord startCalc)
      (ReverseMove.cfg (some .move) none (bits w x) []) (input w x y a):=by
    refine ⟨rfl,rfl,?_⟩
    funext k;cases k <;> simp [project,revLayout,revSlot,input,cfg,owners,initialOwners,ReverseMove.cfg,ReverseMove.owners]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run revLayout .rev (fun _=>.calcWord startCalc) ReverseMove.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some (.calcWord startCalc)) none (MulAdd.input w x y a).stk []:=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some (.calcWord startCalc) at hq
    change r=none at hr
    subst q;subst r;congr 1;funext k
    have hs (j:ReverseMove.Bank):st (revSlot j)=ReverseMove.owners [] (bits w x).reverse j:=by
      have hh:=congrFun hproj j
      simp [project,revLayout,ReverseMove.cfg] at hh;exact hh
    cases k with
    | inr k=>cases k;exact hs .word
    | inl k=>
      by_cases he:k=.mul .multiplier
      · subst k;exact hs .out
      · have hh:=hf (.inl k) (by intro j;cases j <;> simp [revLayout,revSlot,he])
        simpa [input,cfg,owners,initialOwners,Function.update_of_ne he] using hh
  exact he ▸ hz

theorem calc_run (w x y a:ℕ) (hx:x<2^w) (hy:y<2^w) (h:x*y+a<2^w):
    ∃ t≤20*w^2+26*w+11, ∃ v,
      Ticks (TM2.step machine) t (cfg (some (.calcWord startCalc)) none (MulAdd.input w x y a).stk [])
      (cfg (some .done) v (MulAdd.afterAdd w x y a) []):=by
  obtain ⟨t,ht,v,hc⟩:=MulAdd.multiply_accumulate_all w x y a hx hy h
  have hb:Related calcLayout .calcWord (fun _=>.done) (MulAdd.input w x y a)
      (cfg (some (.calcWord startCalc)) none (MulAdd.input w x y a).stk []):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change ((MulAdd.input w x y a).stk k).map id=(MulAdd.input w x y a).stk k
    simp
  obtain ⟨z,hz,hr,hf⟩:=relocate_run calcLayout .calcWord (fun _=>.done) MulAdd.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some .done) v (MulAdd.afterAdd w x y a) []:=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some .done at hq
    change r=v at hr
    subst q;subst r;congr 1;funext k
    cases k with
    | inl k=>have hh:=congrFun hproj k;simp [project,calcLayout] at hh;exact hh
    | inr k=>exact hf _ (by intro j;simp [calcLayout])
  exact ⟨t,ht,v,he ▸ hz⟩

theorem encoded (w x y a:ℕ) (hx:x<2^w) (hy:y<2^w) (h:x*y+a<2^w):
    ∃ t≤20*w^2+27*w+14, ∃ v,
      Ticks (TM2.step machine) t (input w x y a)
        (cfg none v (MulAdd.afterAdd w x y a) []):=by
  obtain ⟨t,ht,v,h₂⟩:=calc_run w x y a hx hy h
  have h₃:TM2.step machine (cfg (some .done) v (MulAdd.afterAdd w x y a) [])=
      some (cfg none v (MulAdd.afterAdd w x y a) []):=rfl
  exact ⟨w+2+t+1,by omega,v,ticks_join (ticks_join (reverse_run w x y a) h₂) (ticks_one h₃)⟩

end SharpSparseBases.Algorithm.Binary.GridWordMulAdd
