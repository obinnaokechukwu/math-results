module
public import SharpSparseBases.AlgorithmMachineChooseWord
public import SharpSparseBases.AlgorithmMachineCopyWord
public import SharpSparseBases.AlgorithmMachineStackLinker

/-! In-place source record-field update: selected old/new word is chosen
physically, copied forward into emptied old owner, then temporary
selected buffer is consumed. Reusable by the repeated best scan. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ChooseField
open Turing StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

inductive Bank | old | fresh | flag | rev | buffer | saved | scratch
deriving DecidableEq, Repr, Fintype

inductive Phase | choose (p:ChooseWord.Phase) | copy (p:CopyWord.Phase) | clear | done
deriving DecidableEq, Repr
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register

def chooseSlot : ChooseWord.Bank→Bank
  | .flag=>.flag | .old=>.old | .fresh=>.fresh | .reverse=>.rev | .out=>.buffer
def chooseLayout : Layout ChooseWord.Alphabet Alphabet :=
  ⟨⟨chooseSlot,by intro i j h;cases i <;> cases j <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def copySlot : CopyWord.Bank→Bank
  | .source=>.buffer | .saved=>.saved | .reverseCopy=>.scratch | .forwardCopy=>.old
def copyLayout : Layout CopyWord.Alphabet Alphabet :=
  ⟨⟨copySlot,by intro i j h;cases i <;> cases j <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine : Phase→Stmt
  | .choose p=>relocate chooseLayout Phase.choose (fun _=>.copy (.read false)) (ChooseWord.machine p)
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.clear) (CopyWord.machine p)
  | .clear=>.pop .buffer (fun _ b=>b) (.goto fun | none=>.done | some _=>.clear)
  | .done=>.halt

def owners (old fresh flag rev buffer saved scratch:List Bool):∀k:Bank,List (Alphabet k)
  | .old=>old | .fresh=>fresh | .flag=>flag | .rev=>rev | .buffer=>buffer | .saved=>saved | .scratch=>scratch
def cfg (q:Option Phase) (r:Register) (old fresh flag rev buffer saved scratch:List Bool):Cfg :=
  ⟨q,r,owners old fresh flag rev buffer saved scratch⟩

theorem stack_calls (p:Phase):stackCalls (machine p)≤3 := by
  cases p with
  | choose p=>rw [machine,relocate_calls];exact (ChooseWord.stack_calls p).trans (by decide)
  | copy p=>rw [machine,relocate_calls];exact CopyWord.stack_calls p
  | clear=>decide
  | done=>decide

set_option linter.unusedSimpArgs false in
private theorem clearStep (x:Bool) (old buf:List Bool) (r:Register) :
    TM2.step machine (cfg (some .clear) r old [] [] [] (x::buf) [] [])=
      some (cfg (some .clear) (some x) old [] [] [] buf [] []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem clearEnd (old:List Bool) (r:Register) :
    TM2.step machine (cfg (some .clear) r old [] [] [] [] [] [])=
      some (cfg (some .done) none old [] [] [] [] [] []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]

theorem clearRun (buf old:List Bool) (r:Register) :
    ∃ z,Ticks (TM2.step machine) buf.length (cfg (some .clear) r old [] [] [] buf [] [])
      (cfg (some .clear) z old [] [] [] [] [] []) := by
  induction buf generalizing r with
  | nil=>exact ⟨r,.nil _⟩
  | cons x buf ih=>
    obtain ⟨z,hz⟩:=ih (some x)
    exact ⟨z,Ticks.cons (clearStep x old buf r) hz⟩

theorem encoded_choose_field (keep:Bool) (old fresh:List Bool) (r:Register) :
    ∃ n≤6*(old.length+fresh.length)+11,Ticks (TM2.step machine) n
      (cfg (some (.choose .choose)) r old fresh [keep] [] [] [] [])
      (cfg none none (if keep then old else fresh) [] [] [] [] [] []) := by
  let sel:=if keep then old else fresh
  obtain ⟨n,hn,h1⟩:=ChooseWord.encoded_choose keep old fresh r
  have hr:Related chooseLayout Phase.choose (fun _=>.copy (.read false))
    (ChooseWord.cfg (some .choose) r [keep] old fresh [] []) (cfg (some (.choose .choose)) r old fresh [keep] [] [] [] []) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;cases k <;> simp [project,chooseLayout,chooseSlot,ChooseWord.cfg,ChooseWord.owners,cfg,owners]
  obtain ⟨s,hs,hv,hf⟩:=halt_to_next chooseLayout Phase.choose (fun _=>.copy (.read false)) ChooseWord.machine machine (fun _=>rfl) h1 hr
  have he:s=owners [] [] [] [] sel [] [] := by
    funext k
    cases k with
    | old=>have hh:=congrFun hv ChooseWord.Bank.old;simpa [project,chooseLayout,chooseSlot,ChooseWord.cfg,ChooseWord.owners,owners] using hh
    | fresh=>have hh:=congrFun hv ChooseWord.Bank.fresh;simpa [project,chooseLayout,chooseSlot,ChooseWord.cfg,ChooseWord.owners,owners] using hh
    | flag=>have hh:=congrFun hv ChooseWord.Bank.flag;simpa [project,chooseLayout,chooseSlot,ChooseWord.cfg,ChooseWord.owners,owners] using hh
    | rev=>have hh:=congrFun hv ChooseWord.Bank.reverse;simpa [project,chooseLayout,chooseSlot,ChooseWord.cfg,ChooseWord.owners,owners] using hh
    | buffer=>have hh:=congrFun hv ChooseWord.Bank.out;simpa [project,chooseLayout,chooseSlot,ChooseWord.cfg,ChooseWord.owners,owners,sel] using hh
    | saved=>exact hf _ (by intro j;cases j <;> decide)
    | scratch=>exact hf _ (by intro j;cases j <;> decide)
  rw [he] at hs
  have h2:=CopyWord.encoded_forward_copy sel none
  have hrel:Related copyLayout Phase.copy (fun _=>.clear)
      (CopyWord.cfg (some (.read false)) none sel [] [] [])
      ⟨some (.copy (.read false)),none,owners [] [] [] [] sel [] []⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k;cases k <;> simp [project,copyLayout,copySlot,CopyWord.cfg,CopyWord.owners,owners]
  obtain ⟨t,ht,hv2,hf2⟩:=halt_to_next copyLayout Phase.copy (fun _=>.clear) CopyWord.machine machine (fun _=>rfl) h2 hrel
  have he2:t=owners sel [] [] [] sel [] [] := by
    funext k
    cases k with
    | old=>have hh:=congrFun hv2 CopyWord.Bank.forwardCopy;simpa [project,copyLayout,copySlot,CopyWord.cfg,CopyWord.owners,owners] using hh
    | buffer=>have hh:=congrFun hv2 CopyWord.Bank.source;simpa [project,copyLayout,copySlot,CopyWord.cfg,CopyWord.owners,owners] using hh
    | saved=>have hh:=congrFun hv2 CopyWord.Bank.saved;simpa [project,copyLayout,copySlot,CopyWord.cfg,CopyWord.owners,owners] using hh
    | scratch=>have hh:=congrFun hv2 CopyWord.Bank.reverseCopy;simpa [project,copyLayout,copySlot,CopyWord.cfg,CopyWord.owners,owners] using hh
    | fresh=>exact hf2 _ (by intro j;cases j <;> decide)
    | flag=>exact hf2 _ (by intro j;cases j <;> decide)
    | rev=>exact hf2 _ (by intro j;cases j <;> decide)
  rw [he2] at ht
  obtain ⟨z,hclear⟩:=clearRun sel sel none
  have h3:=ticks_one (clearEnd sel z)
  have hhalt:TM2.step machine (cfg (some .done) none sel [] [] [] [] [] [])=some (cfg none none sel [] [] [] [] [] []) := rfl
  have hall:=ticks_join (ticks_join (ticks_join (ticks_join hs ht) hclear) h3) (ticks_one hhalt)
  exact ⟨_,by cases keep <;> simp [sel] at * <;> omega,hall⟩

end SharpSparseBases.Algorithm.Binary.ChooseField
