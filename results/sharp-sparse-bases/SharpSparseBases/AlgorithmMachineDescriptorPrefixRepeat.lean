module
public import SharpSparseBases.AlgorithmMachineDescriptorPrefixFrame
import Mathlib.Tactic

/-! Repeated actual weighted source prefix selection. After committing
each choice, consume one real remaining-slot token; if another position
exists, physically seed the empty candidate queue and copy the original
alphabet-count owner into the empty rank counter. The final prefix
stays in the original owner. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorPrefixRepeat
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open DescriptorPrefixStep DescriptorAllCandidates DescriptorCandidateCycle
abbrev Bank:=DescriptorPrefixStep.Bank
abbrev Alphabet:=DescriptorPrefixStep.Alphabet
abbrev Register:=Option Bool
inductive Phase | step (p:DescriptorPrefixStep.Phase) | advance | seed | copy (p:CompactCopy.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def remain:Bank:=.inl (.core (.gen remainingBank))
def rank:Bank:=.inl .rank
def alphabetCount:Bank:=.inl (.core (.gen (.dim 2)))
def queue:Bank:=.inl .out
def work:Bank:=.inl .work
def layout:Layout Alphabet Alphabet:=⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl Bool⟩
def copySlot:CompactCopy.Bank→Bank
 | .source=>alphabetCount | .work=>work | .out=>rank
def copyLayout:Layout CompactCopy.Alphabet Alphabet:=
  ⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine (nz jp jnz ps hs:Bool):Phase→Stmt
 | .step p=>relocate layout Phase.step (fun _=>.advance) (DescriptorPrefixStep.machine nz jp jnz ps hs p)
 | .advance=>.pop remain (fun _ x=>x) (.branch Option.isSome (.load (fun _=>none) (.goto fun _=>.seed)) (.goto fun _=>.done))
 | .seed=>.push queue (fun _=>false) (.goto fun _=>.copy .take)
 | .copy p=>relocate copyLayout Phase.copy (fun _=>.step (.generate .next)) (CompactCopy.machine p)
 | .done=>.halt
def cfg (p:Option Phase) (s:Bank→List Bool):Cfg:=⟨p,none,s⟩
theorem step_run (nz jp jnz ps hs:Bool) (a z:Bank→List Bool) (n:ℕ)
    (h:Ticks (TM2.step (DescriptorPrefixStep.machine nz jp jnz ps hs)) n ⟨some (.generate .next),none,a⟩ ⟨none,none,z⟩):
    Ticks (TM2.step (machine nz jp jnz ps hs)) n (cfg (some (.step (.generate .next))) a) (cfg (some .advance) z):=by
  have hr:Related layout Phase.step (fun _=>.advance) ⟨some (.generate .next),none,a⟩ (cfg (some (.step (.generate .next))) a):=by
    refine ⟨rfl,rfl,?_⟩;funext b;change (a b).map id=a b;simp
  obtain ⟨s,hs,hp,_⟩:=halt_to_next layout Phase.step (fun _=>.advance) (DescriptorPrefixStep.machine nz jp jnz ps hs) (machine nz jp jnz ps hs) (fun _=>rfl) h hr
  have he:s=z:=by funext b;have e:=congrFun hp b;change (s b).map id=z b at e;simpa using e
  rw [he] at hs;exact hs
theorem advance_succ (nz jp jnz ps hs:Bool) (s:Bank→List Bool) (l:ℕ) (h:s remain=List.replicate (l+1) false):
    TM2.step (machine nz jp jnz ps hs) (cfg (some .advance) s)=
      some (cfg (some .seed) (Function.update s remain (List.replicate l false))):=by
  simp [machine,TM2.step,TM2.stepAux,cfg,h,List.replicate_succ]
theorem advance_zero (nz jp jnz ps hs:Bool) (s:Bank→List Bool) (h:s remain=[]):
    TM2.step (machine nz jp jnz ps hs) (cfg (some .advance) s)=some (cfg (some .done) s):=by
  simp [machine,TM2.step,TM2.stepAux,cfg,h]
theorem seed_step (nz jp jnz ps hs:Bool) (s:Bank→List Bool) (h:s queue=[]):
    TM2.step (machine nz jp jnz ps hs) (cfg (some .seed) s)=some (cfg (some (.copy .take)) (Function.update s queue [false])):=by
  simp [machine,TM2.step,TM2.stepAux,cfg,h]
theorem copy_run (nz jp jnz ps hs:Bool) (s:Bank→List Bool) (N:ℕ)
    (hN:s alphabetCount=List.replicate N false) (hRank:s rank=[]) (hWork:s work=[]):
    Ticks (TM2.step (machine nz jp jnz ps hs)) (2*N+3)
      (cfg (some (.copy .take)) s) (cfg (some (.step (.generate .next))) (Function.update s rank (List.replicate N false))):=by
  have h:=CompactCopy.encoded_copy (List.replicate N false) [] none
  have hr:Related copyLayout Phase.copy (fun _=>.step (.generate .next))
      (CompactCopy.cfg .take none (List.replicate N false) [] []) (cfg (some (.copy .take)) s):=by
    refine ⟨rfl,rfl,?_⟩;funext b;cases b <;> simp [project,copyLayout,copySlot,cfg,CompactCopy.cfg,CompactCopy.owners,hN,hRank,hWork]
  obtain ⟨t,ht,hp,hf⟩:=halt_to_next copyLayout Phase.copy (fun _=>.step (.generate .next))
    CompactCopy.machine (machine nz jp jnz ps hs) (fun _=>rfl) h hr
  have he:t=Function.update s rank (List.replicate N false):=by
    funext b
    by_cases hr:b=rank
    · subst b;have e:=congrFun hp CompactCopy.Bank.out
      change (t rank).map id=_ at e;simpa [CompactCopy.owners] using e
    · rw [Function.update_of_ne hr]
      by_cases ha:b=alphabetCount
      · subst b;have e:=congrFun hp CompactCopy.Bank.source
        change (t alphabetCount).map id=List.replicate N false at e;simpa [hN] using e
      · by_cases hw:b=work
        · subst b;have e:=congrFun hp CompactCopy.Bank.work
          change (t work).map id=[] at e;simpa [hWork] using e
        · exact hf b (by intro q;cases q <;> assumption)
  rw [he] at ht
  simpa [cfg] using ht
theorem restart (nz jp jnz ps hs:Bool) (s:Bank→List Bool) (l N:ℕ)
    (h:s remain=List.replicate (l+1) false) (hq:s queue=[]) (hN:s alphabetCount=List.replicate N false)
    (hr:s rank=[]) (hw:s work=[]):
    Ticks (TM2.step (machine nz jp jnz ps hs)) (1+1+(2*N+3)) (cfg (some .advance) s)
      (cfg (some (.step (.generate .next))) (Function.update (Function.update (Function.update s remain (List.replicate l false)) queue [false]) rank (List.replicate N false))):=by
  have h0:=ticks_one (advance_succ nz jp jnz ps hs s l h)
  have h1:=ticks_one (seed_step nz jp jnz ps hs (Function.update s remain (List.replicate l false)) (by rw [Function.update_of_ne (by decide : queue≠remain)];exact hq))
  have h2:=copy_run nz jp jnz ps hs (Function.update (Function.update s remain (List.replicate l false)) queue [false]) N
    (by rw [Function.update_of_ne (by decide : alphabetCount≠queue),Function.update_of_ne (by decide : alphabetCount≠remain)];exact hN)
    (by rw [Function.update_of_ne (by decide : rank≠queue),Function.update_of_ne (by decide : rank≠remain)];exact hr)
    (by rw [Function.update_of_ne (by decide : work≠queue),Function.update_of_ne (by decide : work≠remain)];exact hw)
  exact ticks_join (ticks_join h0 h1) h2

def entry (z:GBank→List Bool) (pre idx:List Bool) (V N:ℕ) (ds:List ℕ):Bank→List Bool:=
  DescriptorPrefixStep.owners (DescriptorAllCandidates.state (some .next) z pre idx N [false]).stk (ready V ds)
def committed (z:GBank→List Bool) (pre idx:List Bool) (V:ℕ) (ds:List ℕ):Bank→List Bool:=
  DescriptorPrefixStep.owners (DescriptorAllCandidates.state none z pre idx 0 []).stk (ready V ds)
theorem restart_state (nz jp jnz ps hs:Bool) (z:GBank→List Bool) (pre idx:List Bool) (V N l:ℕ) (ds:List ℕ)
    (hRemain:z remainingBank=List.replicate (l+1) false) (hN:z (.dim 2)=List.replicate N false):
    Ticks (TM2.step (machine nz jp jnz ps hs)) (1+1+(2*N+3))
      (cfg (some .advance) (committed z pre idx V ds))
      (cfg (some (.step (.generate .next))) (entry (Function.update z remainingBank (List.replicate l false)) pre idx V N ds)):=by
  have h:=restart nz jp jnz ps hs (committed z pre idx V ds) l N hRemain rfl hN rfl rfl
  have he:Function.update (Function.update (Function.update (committed z pre idx V ds) remain (List.replicate l false)) queue [false]) rank (List.replicate N false)=
      entry (Function.update z remainingBank (List.replicate l false)) pre idx V N ds:=by
    funext b
    cases b with
    | inr b=>rfl
    | inl b=>cases b with
      | core b=>cases b with
        | gen b=>
          by_cases hb:b=remainingBank
          · subst b;rfl
          · simp [remain,rank,queue,committed,entry,DescriptorPrefixStep.owners,DescriptorAllCandidates.state,DescriptorCandidateCycle.owners,DescriptorCandidateRearm.owners,Function.update,hb]
        | _=>rfl
      | _=>rfl
  rw [he] at h;exact h
theorem stop (nz jp jnz ps hs:Bool) (s:Bank→List Bool) (h:s remain=[]):
    Ticks (TM2.step (machine nz jp jnz ps hs)) 2 (cfg (some .advance) s) (cfg none s):=by
  exact ticks_join (ticks_one (advance_zero nz jp jnz ps hs s h)) (ticks_one rfl)
end SharpSparseBases.Algorithm.Binary.DescriptorPrefixRepeat
