module
public import SharpSparseBases.AlgorithmMachineCompactCopy
public import SharpSparseBases.AlgorithmMachineRecount

/-! Fixed-dimensional cell address generation from literal unary axis
sizes and coordinate ranks. The physical running axis base is extended
by each actual size, and the address record is emitted from base plus
rank. No supplied absolute offsets or candidate cell wire. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CellAddressWriter
open Turing ConditionalTM2 CountedStackCompiler StackLinker
abbrev tokens:=RowLookup.tokens
inductive Bank (H : ℕ) | size (i : Fin H) | rank (i : Fin H) | base | work | rev | out
deriving DecidableEq, Repr, Fintype
inductive Mode (H : ℕ) | base | rank (i : Fin H) | add (i : Fin H)
deriving DecidableEq, Repr, Fintype
inductive Phase (H : ℕ) | start (i : Fin H) | copy (i : Fin H) (m : Mode H) (p : CompactCopy.Phase)
 | close (i : Fin H) | advance (i : Fin H) | reverse | done
deriving DecidableEq, Repr, Fintype
abbrev Alphabet {H : ℕ} (_ : Bank H):=Bool
abbrev Reg:=Option Bool
abbrev Stmt (H : ℕ):=TM2.Stmt (Alphabet (H:=H)) (Phase H) Reg
abbrev Cfg (H : ℕ):=TM2.Cfg (Alphabet (H:=H)) (Phase H) Reg
def slot {H : ℕ} (m : Mode H) : CompactCopy.Bank→Bank H
 | .source=>match m with | .base=>.base | .rank i=>.rank i | .add i=>.size i
 | .work=>.work
 | .out=>match m with | .base | .rank _=>.rev | .add _=>.base
def layout {H : ℕ} (m : Mode H) : Layout CompactCopy.Alphabet (Alphabet (H:=H)):=
  ⟨⟨slot m,by intro k l h;cases m <;> cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def after {H : ℕ} (i : Fin H) (m : Mode H) : Phase H:=
  match m with | .base=>.copy i (.rank i) .take | .rank _=>.close i | .add _=>.advance i
def machine {H : ℕ} : Phase H→Stmt H
 | .start i=>.push .rev (fun _=>true) (.goto fun _=>.copy i .base .take)
 | .copy i m p=>relocate (layout m) (Phase.copy i m) (fun _=>after i m) (CompactCopy.machine p)
 | .close i=>.push .rev (fun _=>true) (.goto fun _=>.copy i (.add i) .take)
 | .advance i=>if h:i.val+1<H then .goto fun _=>.start ⟨i.val+1,h⟩
    else .push .rev (fun _=>false) (.goto fun _=>.reverse)
 | .reverse=>.pop .rev (fun _ x=>x) (.branch Option.isSome (.push .out (fun r=>r.getD false) (.goto fun _=>.reverse)) (.goto fun _=>.done))
 | .done=>.halt
def owners {H : ℕ} (sizes ranks : Fin H→ℕ) (base rev out : List Bool):Bank H→List Bool
 | .size i=>tokens (sizes i)
 | .rank i=>tokens (ranks i)
 | .base=>base | .rev=>rev | .out=>out | .work=>[]
def cfg {H : ℕ} (p : Phase H) (r : Reg) (sizes ranks : Fin H→ℕ) (base rev out : List Bool):Cfg H:=
 ⟨some p,r,owners sizes ranks base rev out⟩
theorem stack_calls {H : ℕ} (p : Phase H):stackCalls (machine p)≤3 := by
  cases p with
  | copy i m p=>rw [machine,relocate_calls];exact CompactCopy.stack_calls p
  | advance i=>simp only [machine];split <;> simp [stackCalls]
  | start i | close i | reverse | done=>simp [machine,stackCalls]

def src {H : ℕ} (m : Mode H) (sizes ranks : Fin H→ℕ) (base : List Bool):List Bool :=
  match m with | .base=>base | .rank i=>tokens (ranks i) | .add i=>tokens (sizes i)
def dst {H : ℕ} (m : Mode H) (base rev : List Bool):List Bool :=
  match m with | .base | .rank _=>rev | .add _=>base
def newBase {H : ℕ} (m : Mode H) (sizes : Fin H→ℕ) (base : List Bool):List Bool :=
  match m with | .add i=>tokens (sizes i)++base | _=>base
def newRev {H : ℕ} (m : Mode H) (ranks : Fin H→ℕ) (base rev : List Bool):List Bool :=
  match m with | .base=>base++rev | .rank i=>tokens (ranks i)++rev | .add _=>rev
theorem copied {H : ℕ} (i : Fin H) (m : Mode H) (sizes ranks : Fin H→ℕ) (base rev out : List Bool) (r : Reg):
    Ticks (TM2.step machine) (2*(src m sizes ranks base).length+3)
      (cfg (.copy i m .take) r sizes ranks base rev out)
      (cfg (after i m) none sizes ranks (newBase m sizes base) (newRev m ranks base rev) out) := by
  let s:=src m sizes ranks base
  let t:=dst m base rev
  have h:=CompactCopy.encoded_copy s t r
  have hr : Related (layout m) (Phase.copy i m) (fun _=>after i m)
    (CompactCopy.cfg .take r s [] t) (cfg (.copy i m .take) r sizes ranks base rev out) := by
    refine ⟨rfl,rfl,?_⟩;funext k;cases m <;> cases k <;> simp [project,layout,slot,cfg,owners,CompactCopy.cfg,CompactCopy.owners,s,t,src,dst]
  obtain ⟨u,hu,hv,hf⟩:=halt_to_next (layout m) (Phase.copy i m) (fun _=>after i m)
    CompactCopy.machine machine (fun _=>rfl) h hr
  have hg (k : CompactCopy.Bank):u (slot m k)=CompactCopy.owners s [] (s++t) k:=by
    have hh:=congrFun hv k;change (u (slot m k)).map id=_ at hh;simpa using hh
  have he:u=owners sizes ranks (newBase m sizes base) (newRev m ranks base rev) out:=by
    funext k
    cases m with
    | base=>
      cases k with
      | base=>exact hg .source
      | work=>exact hg .work
      | rev=>exact hg .out
      | size j | rank j | out=>apply hf;intro k;cases k <;> simp [layout,slot]
    | rank j=>
      cases k with
      | rank k=>
        by_cases hk:k=j
        · subst k;exact hg .source
        · exact hf (.rank k) (by intro t;cases t <;> simp [layout,slot,hk])
      | work=>exact hg .work
      | rev=>exact hg .out
      | size j | base | out=>apply hf;intro k;cases k <;> simp [layout,slot]
    | add j=>
      cases k with
      | size k=>
        by_cases hk:k=j
        · subst k;exact hg .source
        · exact hf (.size k) (by intro t;cases t <;> simp [layout,slot,hk])
      | work=>exact hg .work
      | base=>exact hg .out
      | rank j | rev | out=>apply hf;intro k;cases k <;> simp [layout,slot]
  subst u
  exact hu

set_option linter.unusedSimpArgs false in
theorem axis_run {H : ℕ} (i : Fin H) (sizes ranks : Fin H→ℕ) (p : ℕ) (rev out : List Bool) (r : Reg):
    Ticks (TM2.step machine) (2*(p+ranks i+sizes i)+11)
      (cfg (.start i) r sizes ranks (tokens p) rev out)
      (cfg (.advance i) none sizes ranks (tokens (p+sizes i)) ((Recount.addrWire (p+ranks i)).reverse++rev) out) := by
  have h1 : TM2.step machine (cfg (.start i) r sizes ranks (tokens p) rev out)=
      some (cfg (.copy i .base .take) r sizes ranks (tokens p) (true::rev) out) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update];funext k;cases k <;> rfl
  have h2:=copied i (.base : Mode H) sizes ranks (tokens p) (true::rev) out r
  change Ticks (TM2.step machine) _ _ (cfg (.copy i (.rank i) .take) none sizes ranks (tokens p) (tokens p++true::rev) out) at h2
  have h3:=copied i (.rank i) sizes ranks (tokens p) (tokens p++true::rev) out none
  change Ticks (TM2.step machine) _ _ (cfg (.close i) none sizes ranks (tokens p) (tokens (ranks i)++(tokens p++true::rev)) out) at h3
  have h4 : TM2.step machine (cfg (.close i) none sizes ranks (tokens p) (tokens (ranks i)++(tokens p++true::rev)) out)=
      some (cfg (.copy i (.add i) .take) none sizes ranks (tokens p) ((Recount.addrWire (p+ranks i)).reverse++rev) out) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update,Recount.addrWire,RowLookup.tokens,List.reverse_append,List.append_assoc,Nat.add_comm]
    funext k;cases k <;> simp [owners,Function.update,←List.append_assoc,Nat.add_comm]
  have h5:=copied i (.add i) sizes ranks (tokens p) ((Recount.addrWire (p+ranks i)).reverse++rev) out none
  have hfin:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_one h1) h2) h3) (ticks_one h4)) h5
  simp only [src,RowLookup.tokens,List.length_replicate] at hfin
  have htime : 1+(2*p+3)+(2*ranks i+3)+1+(2*sizes i+3)=2*(p+ranks i+sizes i)+11:=by omega
  rw [htime] at hfin
  simpa [after,newBase,newRev,RowLookup.tokens,Nat.add_comm] using hfin

-- Finite controller recursion over the fixed axis count.
def addressesFrom {H : ℕ} (i : Fin H) (sizes ranks : Fin H→ℕ) (p : ℕ) : List ℕ :=
  (p+ranks i)::(if h:i.val+1<H then addressesFrom ⟨i.val+1,h⟩ sizes ranks (p+sizes i) else [])
termination_by H-i.val
decreasing_by omega
def baseFrom {H : ℕ} (i : Fin H) (sizes : Fin H→ℕ) (p : ℕ) : ℕ :=
  if h:i.val+1<H then baseFrom ⟨i.val+1,h⟩ sizes (p+sizes i) else p+sizes i
termination_by H-i.val
decreasing_by omega
def priceFrom {H : ℕ} (i : Fin H) (sizes ranks : Fin H→ℕ) (p : ℕ) : ℕ :=
  2*(p+ranks i+sizes i)+12+(if h:i.val+1<H then priceFrom ⟨i.val+1,h⟩ sizes ranks (p+sizes i) else 0)
termination_by H-i.val
decreasing_by omega
set_option linter.unusedSimpArgs false in
theorem axes_run {H : ℕ} (i : Fin H) (sizes ranks : Fin H→ℕ) (p : ℕ) (rev out : List Bool) (r : Reg):
    Ticks (TM2.step machine) (priceFrom i sizes ranks p)
      (cfg (.start i) r sizes ranks (tokens p) rev out)
      (cfg .reverse none sizes ranks (tokens (baseFrom i sizes p)) ((Recount.cellWire (addressesFrom i sizes ranks p)).reverse++rev) out) := by
  have h:=axis_run i sizes ranks p rev out r
  by_cases hi:i.val+1<H
  · have hnext : TM2.step machine (cfg (.advance i) none sizes ranks (tokens (p+sizes i)) ((Recount.addrWire (p+ranks i)).reverse++rev) out)=
      some (cfg (.start ⟨i.val+1,hi⟩) none sizes ranks (tokens (p+sizes i)) ((Recount.addrWire (p+ranks i)).reverse++rev) out) := by
      simp [TM2.step,TM2.stepAux,machine,hi,cfg]
    have h2:=axes_run ⟨i.val+1,hi⟩ sizes ranks (p+sizes i) ((Recount.addrWire (p+ranks i)).reverse++rev) out none
    rw [priceFrom,addressesFrom,baseFrom]
    simp only [hi,dite_true,Recount.cellWire,List.flatMap_cons,List.append_assoc,List.reverse_append]
    simpa [Recount.cellWire,List.reverse_append,List.append_assoc,Nat.add_assoc] using ticks_join (ticks_join h (ticks_one hnext)) h2
  · have hnext : TM2.step machine (cfg (.advance i) none sizes ranks (tokens (p+sizes i)) ((Recount.addrWire (p+ranks i)).reverse++rev) out)=
      some (cfg .reverse none sizes ranks (tokens (p+sizes i)) (false::((Recount.addrWire (p+ranks i)).reverse++rev)) out) := by
      simp [TM2.step,TM2.stepAux,machine,hi,cfg,owners,Function.update]
      funext k;cases k <;> rfl
    rw [priceFrom,addressesFrom,baseFrom]
    simp only [hi,dite_false,Nat.add_zero,Recount.cellWire,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.reverse_append]
    simpa [List.append_assoc] using ticks_join h (ticks_one hnext)
termination_by H-i.val
decreasing_by omega

set_option linter.unusedSimpArgs false in
theorem reverse_step {H : ℕ} (x : Bool) (sizes ranks : Fin H→ℕ) (base rev out : List Bool) (r : Reg):
    TM2.step machine (cfg .reverse r sizes ranks base (x::rev) out)=
      some (cfg .reverse (some x) sizes ranks base rev (x::out)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update];funext k;cases k <;> rfl
theorem reverse_run {H : ℕ} (sizes ranks : Fin H→ℕ) (base rev out : List Bool) (r : Reg):
    ∃ z,Ticks (TM2.step machine) rev.length (cfg .reverse r sizes ranks base rev out)
      (cfg .reverse z sizes ranks base [] (rev.reverse++out)) := by
  induction rev generalizing out r with
  | nil=>exact ⟨r,.nil _⟩
  | cons x xs ih=>
    obtain ⟨z,h⟩:=ih (x::out) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (reverse_step x sizes ranks base xs out r) h⟩
def input {H : ℕ} (hH : 0<H) (sizes ranks : Fin H→ℕ):Cfg H:=cfg (.start ⟨0,hH⟩) none sizes ranks [] [] []
def output {H : ℕ} (hH : 0<H) (sizes ranks : Fin H→ℕ):Cfg H:=
  ⟨none,none,owners sizes ranks (tokens (baseFrom ⟨0,hH⟩ sizes 0)) [] (Recount.cellWire (addressesFrom ⟨0,hH⟩ sizes ranks 0))⟩
set_option linter.unusedSimpArgs false in
theorem encoded {H : ℕ} (hH : 0<H) (sizes ranks : Fin H→ℕ):
    Ticks (TM2.step machine) (priceFrom ⟨0,hH⟩ sizes ranks 0+(Recount.cellWire (addressesFrom ⟨0,hH⟩ sizes ranks 0)).length+2)
      (input hH sizes ranks) (output hH sizes ranks) := by
  let i:Fin H:=⟨0,hH⟩
  let base:=tokens (baseFrom i sizes 0)
  let wire:=Recount.cellWire (addressesFrom i sizes ranks 0)
  have h1:=axes_run i sizes ranks 0 [] [] none
  simp only [List.append_nil] at h1
  obtain ⟨z,h2⟩:=reverse_run sizes ranks base wire.reverse [] none
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h2
  have h3 : TM2.step machine (cfg .reverse z sizes ranks base [] wire)=
      some (cfg .done none sizes ranks base [] wire) := by simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  have h4 : TM2.step machine (cfg .done none sizes ranks base [] wire)=some (output hH sizes ranks):=rfl
  have h:=ticks_join (ticks_join (ticks_join h1 h2) (ticks_one h3)) (ticks_one h4)
  simpa [Nat.add_assoc,input,i,wire,base,RowLookup.tokens] using h
end SharpSparseBases.Algorithm.Binary.CellAddressWriter
