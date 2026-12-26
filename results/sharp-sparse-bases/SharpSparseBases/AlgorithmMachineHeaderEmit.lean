module
public import SharpSparseBases.AlgorithmMachineRawHeader
public import SharpSparseBases.AlgorithmMachineCopyWord
public import SharpSparseBases.AlgorithmMachineFieldEmit
import Mathlib.Tactic
/-! Fixed-header physical emission from actual owner words. Repeated
logical fields alias one protected source word; each occurrence is
copied and emitted by actual paid transitions, in reverse field order
to prepend the canonical header to the untouched existing tail. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.HeaderEmit
open Turing StackLinker CountedStackCompiler ConditionalTM2
variable {S:Type} [DecidableEq S] {K:ℕ}
inductive Bank (S:Type) | source (s:S) | saved | rev | copy | emitRev | emitCount | out
deriving DecidableEq,Repr,Fintype
inductive Phase (K:ℕ) | copy (i:Fin K) (p:CopyWord.Phase) | emit (i:Fin K) (p:FieldEmit.Phase) | done
deriving DecidableEq,Repr,Fintype,Inhabited
abbrev Alphabet (S:Type) (_:Bank S):Type:=Bool
abbrev Reg:=Option Bool
abbrev Stmt (S:Type) (K:ℕ):=TM2.Stmt (Alphabet S) (Phase K) Reg
abbrev Cfg (S:Type) (K:ℕ):=TM2.Cfg (Alphabet S) (Phase K) Reg
def copySlot (s:S):CopyWord.Bank→Bank S
  | .source=>.source s | .saved=>.saved | .reverseCopy=>.rev | .forwardCopy=>.copy
def copyLayout (s:S):Layout CopyWord.Alphabet (Alphabet S):=
  ⟨⟨copySlot s,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def emitSlot:FieldEmit.Bank→Bank S
  | .word=>.copy | .rev=>.emitRev | .count=>.emitCount | .out=>.out
def emitLayout (S:Type):Layout FieldEmit.Alphabet (Alphabet S):=
  ⟨⟨emitSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def atCount (K n:ℕ):Phase K:=
  if h:0<n ∧ n≤K then .copy ⟨n-1,by omega⟩ (.read false) else .done
def machine (src:Fin K→S):Phase K→Stmt S K
  | .copy i p=>relocate (copyLayout (src i)) (Phase.copy i) (fun _=>.emit i .read) (CopyWord.machine p)
  | .emit i p=>relocate (emitLayout S) (Phase.emit i) (fun _=>atCount K i.val) (FieldEmit.machine p)
  | .done=>.halt
def owners (words:S→List Bool) (copy out:List Bool):Bank S→List Bool
  | .source s=>words s | .copy=>copy | .out=>out | _=>[]
def cfg (p:Option (Phase K)) (v:Reg) (words:S→List Bool) (copy out:List Bool):Cfg S K:=
  ⟨p,v,owners words copy out⟩
omit [DecidableEq S] in
theorem stack_calls (src:Fin K→S) (p:Phase K):stackCalls (machine src p)≤3:=by
  cases p with
  | copy i p=>rw [machine,relocate_calls];exact CopyWord.stack_calls p
  | emit i p=>rw [machine,relocate_calls];exact FieldEmit.stack_calls p
  | done=>simp [machine,stackCalls]
theorem copyRun (src:Fin K→S) (i:Fin K) (words:S→List Bool) (out:List Bool):
    Ticks (TM2.step (machine src)) (3*(words (src i)).length+4)
      (cfg (some (.copy i (.read false))) none words [] out)
      (cfg (some (.emit i .read)) none words (words (src i)) out):=by
  obtain ⟨s,h,hp,hf⟩:=halt_to_next (copyLayout (src i)) (Phase.copy i) (fun _=>.emit i .read)
    CopyWord.machine (machine src) (fun _=>rfl) (CopyWord.encoded_forward_copy (words (src i)) none)
    (b:=cfg (some (.copy i (.read false))) none words [] out)
    ⟨rfl,rfl,by funext k;cases k <;> change List.map id _=_ <;> rw [List.map_id] <;> rfl⟩
  have he:s=owners words (words (src i)) out:=by
    funext k
    by_cases hex:∃j,k=copySlot (src i) j
    · obtain ⟨j,rfl⟩:=hex
      have H:=congrFun hp j;change List.map id _=_ at H;rw [List.map_id] at H
      cases j <;> exact H
    · have H:=hf k (fun j h=>hex ⟨j,h⟩)
      rw [H]
      cases k <;> first | rfl | exact (hex ⟨.forwardCopy,rfl⟩).elim
  rw [he] at h;exact h
theorem emitRun (src:Fin K→S) (i:Fin K) (words:S→List Bool) (out:List Bool):
    Ticks (TM2.step (machine src)) (3*(words (src i)).length+5)
      (cfg (some (.emit i .read)) none words (words (src i)) out)
      (cfg (some (atCount K i.val)) none words [] (FieldParse.wire (words (src i))++out)):=by
  obtain ⟨s,h,hp,hf⟩:=halt_to_next (emitLayout S) (Phase.emit i) (fun _=>atCount K i.val)
    FieldEmit.machine (machine src) (fun _=>rfl) (FieldEmit.encoded_field (words (src i)) out none)
    (b:=cfg (some (.emit i .read)) none words (words (src i)) out)
    ⟨rfl,rfl,by funext k;cases k <;> change List.map id _=_ <;> rw [List.map_id] <;> rfl⟩
  have he:s=owners words [] (FieldParse.wire (words (src i))++out):=by
    funext k
    by_cases hex:∃j,k=emitSlot j
    · obtain ⟨j,rfl⟩:=hex
      have H:=congrFun hp j;change List.map id _=_ at H;rw [List.map_id] at H
      cases j <;> exact H
    · have H:=hf k (fun j h=>hex ⟨j,h⟩)
      rw [H]
      cases k <;> first | rfl | exact (hex ⟨.word,rfl⟩).elim | exact (hex ⟨.out,rfl⟩).elim
  rw [he] at h;exact h

theorem runFrom (src:Fin K→S) (words:S→List Bool) (tail:List Bool) (n:ℕ) (hn:n≤K)
    (w:ℕ) (hw:∀i,(words (src i)).length≤w):
    ∃t≤n*(6*w+9),Ticks (TM2.step (machine src)) t
      (cfg (some (atCount K n)) none words [] (RawHeader.wireFrom (words∘src) n++tail))
      (cfg (some .done) none words [] (RawHeader.wireFrom (words∘src) 0++tail)):=by
  induction n with
  | zero=>exact ⟨0,by simp,.nil _⟩
  | succ n ih=>
    let i:Fin K:=⟨n,by omega⟩
    have h1:=copyRun src i words (RawHeader.wireFrom (words∘src) (n+1)++tail)
    have h2:=emitRun src i words (RawHeader.wireFrom (words∘src) (n+1)++tail)
    have he:RawHeader.wireFrom (words∘src) n=FieldParse.wire (words (src i))++RawHeader.wireFrom (words∘src) (n+1):=by
      unfold RawHeader.wireFrom
      rw [RawHeader.pending_step _ _ i.isLt];rfl
    rw [←List.append_assoc,←he] at h2
    obtain ⟨t,ht,hr⟩:=ih (by omega)
    have hfirst:atCount K (n+1)=.copy i (.read false):=by simp [atCount,hn,i]
    refine ⟨(3*(words (src i)).length+4)+(3*(words (src i)).length+5)+t,?_,?_⟩
    · have hW:=hw i
      rw [Nat.add_mul,Nat.one_mul]
      omega
    · rw [hfirst]
      exact ticks_join (ticks_join h1 h2) hr
theorem encoded (src:Fin K→S) (words:S→List Bool) (tail:List Bool) (w:ℕ)
    (hw:∀i,(words (src i)).length≤w):
    ∃t≤K*(6*w+9)+1,Ticks (TM2.step (machine src)) t
      (cfg (some (atCount K K)) none words [] tail)
      (cfg none none words [] (RawHeader.wireFrom (words∘src) 0++tail)):=by
  obtain ⟨t,ht,h⟩:=runFrom src words tail K (Nat.le_refl _) w hw
  have he:RawHeader.wireFrom (words∘src) K=[]:=by
    unfold RawHeader.wireFrom RawHeader.pending
    rw [List.drop_eq_nil_of_le (by simp)];rfl
  rw [he,List.nil_append] at h
  have hstop:TM2.step (machine src) (cfg (some .done) none words [] (RawHeader.wireFrom (words∘src) 0++tail))=
      some (cfg none none words [] (RawHeader.wireFrom (words∘src) 0++tail)):=rfl
  exact ⟨t+1,by omega,ticks_join h (ticks_one hstop)⟩
end SharpSparseBases.Algorithm.Binary.HeaderEmit
