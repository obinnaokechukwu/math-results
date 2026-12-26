module
public import SharpSparseBases.AlgorithmMachineTwoFrameLibrary
public import SharpSparseBases.AlgorithmMachineTwoFrameCaps

/-! Fixed physical library operations. All source parameter and table
owners are retained, apart from explicitly designated auxiliary pops.
Each operation has its own checked finite bank routing. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoLibraryOps
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoFrameLibrary (Base)
inductive Aux | rawK | futureCount | markedCount deriving DecidableEq,Fintype
abbrev Data:=Base⊕Aux
inductive Bank | data (j:Data) | work (j:Fin 7) deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
abbrev Route:={q:Data×Data // q.1≠q.2}
def source (p:Route):Bank:=.data p.val.1
def dest (p:Route):Bank:=.data p.val.2
inductive Op
  | copy (p:Route) | bits (p:Route) (m:TwoTemplateBits.Mode)
  | caps (init pair:Bool) | denom | push (b:Bank) (v:Bool) | pop (b:Bank)
  deriving DecidableEq,Fintype
inductive Phase
  | copy (p:CompactCopy.Phase) | bits (p:TwoTemplateBits.Phase)
  | caps (p:TwoFrameCaps.Phase) | denom (p:OnesWire.Phase) | simple | done
  deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def copySlot (p:Route):CompactCopy.Bank→Bank
  | .source=>source p | .out=>dest p | .work=>.work 0
def copyLayout (p:Route):Layout CompactCopy.Alphabet Alphabet:=
  ⟨⟨copySlot p,by intro a b h;cases a <;> cases b <;> first | rfl | (exact (p.property (Bank.data.inj h)).elim) | (exact (p.property (Bank.data.inj h.symm)).elim) | cases h⟩,fun _=>Equiv.refl Bool⟩
def bitsSlot (p:Route):TwoTemplateBits.Bank→Bank
  | .source=>source p | .out=>dest p | .saved=>.work 0
def bitsLayout (p:Route):Layout TwoTemplateBits.Alphabet Alphabet:=
  ⟨⟨bitsSlot p,by intro a b h;cases a <;> cases b <;> first | rfl | (exact (p.property (Bank.data.inj h)).elim) | (exact (p.property (Bank.data.inj h.symm)).elim) | cases h⟩,fun _=>Equiv.refl Bool⟩
def base (j:Base):Bank:=.data (.inl j)
def aux (j:Aux):Bank:=.data (.inr j)
def future (init:Bool):Bank:=if init then base .zeroB else aux .futureCount
def capsSlot (init pair:Bool):TwoFrameCaps.Bank→Bank
  | .future=>future init | .marked=>aux .markedCount
  | .child .width=>base .zeroW
  | .child .cap=>base (.cap init pair)
  | .child .query=>base (.query init pair)
  | .child .count=>.work 0
  | .child .countCopy=>.work 1
  | .child .word=>.work 2
  | .child .work=>.work 3
def capsLayout (init pair:Bool):Layout TwoFrameCaps.Alphabet Alphabet:=
  ⟨⟨capsSlot init pair,by
      cases init <;> cases pair <;> intro a b h <;> cases a <;> cases b <;>
        first | rfl | cases h | (rename_i a;cases a <;> cases h) |
        (rename_i a b;cases a <;> cases b <;> first | rfl | cases h)⟩,fun _=>Equiv.refl Bool⟩
def denomSlot:OnesWire.Bank→Bank
  | .width=>base .zeroV | .out=>base .denomOne
  | .saved=>.work 0 | .record=>.work 1 | .count=>.work 2 | .work=>.work 3
def denomLayout:Layout OnesWire.Alphabet Alphabet:=
  ⟨⟨denomSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def go (p:Phase):Stmt:=.goto fun _=>p
def machine (op:Op):Phase→Stmt
  | .copy q=>match op with | .copy p=>relocate (copyLayout p) Phase.copy (fun _=>.done) (CompactCopy.machine q) | _=>.halt
  | .bits q=>match op with | .bits p m=>relocate (bitsLayout p) Phase.bits (fun _=>.done) (TwoTemplateBits.machine m q) | _=>.halt
  | .caps q=>match op with | .caps i p=>relocate (capsLayout i p) Phase.caps (fun _=>.done) (TwoFrameCaps.machine q) | _=>.halt
  | .denom q=>match op with | .denom=>relocate denomLayout Phase.denom (fun _=>.done) (OnesWire.machine q) | _=>.halt
  | .simple=>match op with
      | .push b v=>.push b (fun _=>v) (go .done)
      | .pop b=>.pop b (fun _ _=>none) (go .done)
      | _=>.halt
  | .done=>.halt
def start (op:Op):Phase:=
  match op with
  | .copy _=>.copy .take | .bits _ _=>.bits .init
  | .caps _ pair=>.caps (.coord (if pair then 2 else 1) (.cap .start))
  | .denom=>.denom .init | _=>.simple
def cfg (p:Option Phase) (s:Bank→List Bool):Cfg:=⟨p,none,s⟩
theorem stack_calls (op:Op) (p:Phase):stackCalls (machine op p)≤4:=by
  cases p with
  | copy q=>cases op <;> simp [machine,relocate_calls,stackCalls]
            exact (CompactCopy.stack_calls q).trans (by decide)
  | bits q=>cases op <;> simp [machine,relocate_calls,stackCalls]
            exact (TwoTemplateBits.stack_calls _ q).trans (by decide)
  | caps q=>cases op <;> simp [machine,relocate_calls,stackCalls]
            exact (TwoFrameCaps.stack_calls q).trans (by decide)
  | denom q=>cases op <;> simp [machine,relocate_calls,stackCalls]
             exact OnesWire.stack_calls q
  | simple=>cases op <;> simp [machine,stackCalls,go]
  | done=>simp [machine,stackCalls]

theorem transfer {K Λ:Type} [DecidableEq K]
    (op:Op) (L:Layout (fun _:K=>Bool) Alphabet) (tag:Λ→Phase)
    (child:Λ→TM2.Stmt (fun _:K=>Bool) Λ Register)
    (hcode:∀ q,machine op (tag q)=relocate L tag (fun _=>.done) (child q))
    {n:ℕ} {a:TM2.Cfg (fun _:K=>Bool) Λ Register} {s:K→List Bool}
    {b:Cfg} {o:Bank→List Bool}
    (h:Ticks (TM2.step child) n a ⟨none,none,s⟩)
    (hb:Related L tag (fun _=>.done) a b)
    (ho:project L o=s)
    (hf:∀ j,(∀ k,j≠L.slot k) → o j=b.stk j):
    Ticks (TM2.step (machine op)) (n+1) b ⟨none,none,o⟩:=by
  obtain ⟨u,hu,hp,huf⟩:=halt_to_next L tag (fun _=>.done) child (machine op) hcode h hb
  have he:u=o:=by
    funext j;by_cases hj:∃ k,j=L.slot k
    · obtain ⟨k,rfl⟩:=hj
      have h1:=congrFun hp k
      have h2:=congrFun ho k
      rw [←h2] at h1
      have hh:=congrArg (List.map (L.symbols k)) h1
      simpa [project,List.map_map,Function.comp_def] using hh
    · rw [huf j (fun k e=>hj ⟨k,e⟩),hf j (fun k e=>hj ⟨k,e⟩)]
  subst u
  exact ticks_join hu (ticks_one rfl)

theorem push_run (b:Bank) (v:Bool) (s:Bank→List Bool):
    Ticks (TM2.step (machine (.push b v))) 2 (cfg (some .simple) s)
      (cfg none (Function.update s b (v::s b))):=by
  have h:TM2.step (machine (.push b v)) (cfg (some .simple) s)=some (cfg (some .done) (Function.update s b (v::s b))):=rfl
  exact ticks_join (ticks_one h) (ticks_one rfl)
theorem pop_run (b:Bank) (s:Bank→List Bool):
    Ticks (TM2.step (machine (.pop b))) 2 (cfg (some .simple) s)
      (cfg none (Function.update s b (s b).tail)):=by
  have h:TM2.step (machine (.pop b)) (cfg (some .simple) s)=some (cfg (some .done) (Function.update s b (s b).tail)):=rfl
  exact ticks_join (ticks_one h) (ticks_one rfl)
end SharpSparseBases.Algorithm.Binary.TwoLibraryOps
