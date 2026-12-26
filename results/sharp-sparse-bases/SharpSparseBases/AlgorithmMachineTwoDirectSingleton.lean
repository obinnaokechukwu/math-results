module
public import SharpSparseBases.AlgorithmMachineTwoTrialEmit
public import SharpSparseBases.AlgorithmMachineMaskRankSet

/-! Actual direct H2 singleton generator from the fixed row's original
unary output-rank stream. One rank is parsed at a time, an actual
one-hot column mask is formed, paired with the fixed row mask, and
the real record is prepended. Changed mask is physically drained
before the next source target. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectSingleton
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | stream | zero | index | saved | copyWork | emit (j:TwoTrialEmit.Bank) deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | head | index | copy (p:CompactCopy.Phase) | set (p:MaskRankSet.Phase)
  | emit (p:TwoTrialEmit.Phase) | clear | done | error deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def copySlot:CompactCopy.Bank→Bank
  | .source=>.zero | .work=>.copyWork | .out=>.emit .col
def copyLayout:Layout CompactCopy.Alphabet Alphabet:=⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def setSlot:MaskRankSet.Bank→Bank
  | .index=>.index | .mask=>.emit .col | .saved=>.saved
def setLayout:Layout MaskRankSet.Alphabet Alphabet:=⟨⟨setSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def emitLayout:Layout TwoTrialEmit.Alphabet Alphabet:=⟨⟨Bank.emit,fun _ _ h=>Bank.emit.inj h⟩,fun _=>Equiv.refl Bool⟩
def go (p:Phase):Stmt:=.goto fun _=>p
def machine:Phase→Stmt
  | .head=>.pop .stream (fun _ x=>x) (.goto fun | some true=>.index | some false=>.done | _=>.error)
  | .index=>.pop .stream (fun _ x=>x) (.branch (·=some false) (.push .index (fun _=>false) (go .index))
      (.goto fun | some true=>.copy .take | _=>.error))
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.set .index) (CompactCopy.machine p)
  | .set p=>relocate setLayout Phase.set (fun _=>.emit (.copy false .take)) (MaskRankSet.machine p)
  | .emit p=>relocate emitLayout Phase.emit (fun _=>.clear) (TwoTrialEmit.machine p)
  | .clear=>.pop (.emit .col) (fun _ x=>x) (.branch Option.isSome (go .clear) (go .head))
  | .done | .error=>.halt
def owners (stream zero idx row col out:List Bool):Bank→List Bool
  | .stream=>stream | .zero=>zero | .index=>idx | .emit j=>TwoTrialEmit.owners row col [] out j | _=>[]
def cfg (q:Option Phase) (r:Register) (stream zero idx row col out:List Bool):Cfg:=⟨q,r,owners stream zero idx row col out⟩
theorem calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | copy p=>rw [machine,relocate_calls];exact CompactCopy.stack_calls p
  | set p=>rw [machine,relocate_calls];exact (MaskRankSet.stack_calls p).trans (by decide)
  | emit p=>rw [machine,relocate_calls];exact TwoTrialEmit.stack_calls p
  | _=>decide
set_option linter.unusedSimpArgs false in
theorem parse_rank (j:ℕ) (tail zero idx row out:List Bool) (r:Register):
    Ticks (TM2.step machine) (j+1)
      (cfg (some .index) r (List.replicate j false++true::tail) zero idx row [] out)
      (cfg (some (.copy .take)) (some true) tail zero (List.replicate j false++idx) row [] out):=by
  induction j generalizing idx r with
  | zero=>apply ticks_one;simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update];funext j;cases j <;> rfl
  | succ j ih=>
    have h:TM2.step machine (cfg (some .index) r (List.replicate (j+1) false++true::tail) zero idx row [] out)=
      some (cfg (some .index) (some false) (List.replicate j false++true::tail) zero (false::idx) row [] out):=by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update,List.replicate_succ];funext j;cases j <;> rfl
    simpa [List.replicate_succ',List.append_assoc] using Ticks.cons h (ih (false::idx) (some false))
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
theorem copy_run (tail zero idx row out:List Bool):
    Ticks (TM2.step machine) (2*zero.length+3)
      (cfg (some (.copy .take)) (some true) tail zero idx row [] out)
      (cfg (some (.set .index)) none tail zero idx row zero out):=by
  have h:=CompactCopy.encoded_copy zero [] (some true)
  simp only [List.append_nil] at h
  apply stage copyLayout Phase.copy (.set .index) CompactCopy.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,copyLayout,copySlot,cfg,owners,CompactCopy.cfg,CompactCopy.owners,TwoTrialEmit.owners]
  · funext j;cases j <;> simp [project,copyLayout,copySlot,owners,CompactCopy.owners,TwoTrialEmit.owners]
  · intro j hj;cases j with
    | emit j=>cases j <;> first | rfl | exact (hj .out rfl).elim
    | _=>rfl
theorem set_run (j:ℕ) (tail zero row out:List Bool) (hj:j<zero.length):
    Ticks (TM2.step machine) (3*j+4)
      (cfg (some (.set .index)) none tail zero (List.replicate j false) row zero out)
      (cfg (some (.emit (.copy false .take))) none tail zero [] row (zero.set j true) out):=by
  apply stage setLayout Phase.set (.emit (.copy false .take)) MaskRankSet.machine (fun _=>rfl) (MaskRankSet.encoded zero j hj none)
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,setLayout,setSlot,cfg,owners,MaskRankSet.cfg,MaskRankSet.owners,TwoTrialEmit.owners]
  · funext k;cases k <;> simp [project,setLayout,setSlot,owners,MaskRankSet.owners,TwoTrialEmit.owners]
  · intro k hk;cases k with
    | index=>exact (hk .index rfl).elim
    | emit k=>cases k <;> first | rfl | exact (hk .mask rfl).elim
    | _=>rfl
theorem emit_run (tail zero row col out:List Bool):
    Ticks (TM2.step machine) (5*(row.length+col.length)+13)
      (cfg (some (.emit (.copy false .take))) none tail zero [] row col out)
      (cfg (some .clear) none tail zero [] row col (true::FieldParse.wire (row++col)++out)):=by
  apply stage emitLayout Phase.emit .clear TwoTrialEmit.machine (fun _=>rfl) (TwoTrialEmit.encoded row col out)
  · refine ⟨rfl,rfl,?_⟩;funext j;change (TwoTrialEmit.owners row col [] out j).map id=_;simp [TwoTrialEmit.input,TwoTrialEmit.cfg]
  · funext j;change (TwoTrialEmit.owners row col [] _ j).map id=_;simp
  · intro j hj;cases j with
    | emit j=>exact (hj j rfl).elim
    | _=>rfl
set_option linter.unusedSimpArgs false in
theorem clear_run (tail zero row col out:List Bool) (r:Register):
    Ticks (TM2.step machine) (col.length+1) (cfg (some .clear) r tail zero [] row col out)
      (cfg (some .head) none tail zero [] row [] out):=by
  induction col generalizing r with
  | nil=>apply ticks_one;simp [machine,TM2.step,TM2.stepAux,cfg,owners,TwoTrialEmit.owners,go,Function.update]
  | cons b col ih=>
    have h:TM2.step machine (cfg (some .clear) r tail zero [] row (b::col) out)=
      some (cfg (some .clear) (some b) tail zero [] row col out):=by
        simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update,TwoTrialEmit.owners]
        funext j;cases j with
        | emit j=>cases j <;> rfl
        | _=>rfl
    simpa using Ticks.cons h (ih (some b))
def record (row zero:List Bool) (j:ℕ):List Bool:=true::FieldParse.wire (row++zero.set j true)
theorem one (j:ℕ) (tail zero row out:List Bool) (hj:j<zero.length):
    Ticks (TM2.step machine) (4*j+3*zero.length+5*(row.length+zero.length)+23)
      (cfg (some .head) none (Recount.addrWire j++tail) zero [] row [] out)
      (cfg (some .head) none tail zero [] row [] (record row zero j++out)):=by
  have h0:TM2.step machine (cfg (some .head) none (Recount.addrWire j++tail) zero [] row [] out)=
    some (cfg (some .index) (some true) (List.replicate j false++true::tail) zero [] row [] out):=by
      simp [Recount.addrWire,machine,TM2.step,TM2.stepAux,cfg,owners,List.append_assoc]
      funext k;cases k <;> rfl
  have h1:=parse_rank j tail zero [] row out (some true)
  simp only [List.append_nil] at h1
  have h2:=copy_run tail zero (List.replicate j false) row out
  have h3:=set_run j tail zero row out hj
  have h4:=emit_run tail zero row (zero.set j true) out
  have h5:=clear_run tail zero row (zero.set j true) (record row zero j++out) none
  have h:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_one h0) h1) h2) h3) h4) h5
  simp only [List.length_set,record,List.cons_append] at h ⊢
  convert h using 1;omega
end SharpSparseBases.Algorithm.Binary.TwoDirectSingleton
