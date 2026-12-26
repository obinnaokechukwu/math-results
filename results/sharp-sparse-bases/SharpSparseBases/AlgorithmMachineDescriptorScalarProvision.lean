module
public import SharpSparseBases.AlgorithmMachineDescriptorContextProvision
public import SharpSparseBases.AlgorithmMachineOnesWireSource
import Mathlib.Tactic

/-! Physical scalar preparation shared by the initial two weighted scores and
the repeated candidate-prefix selector. The source arithmetic pool remains
unchanged. Every count, width, denominator record, and binary multiplier is
copied, incremented, or reversed by an actual stack transition. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorScalarProvision
open Turing StackLinker CountedStackCompiler ConditionalTM2
open DescriptorContextProvision (tok pool)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
inductive Work | zeroV | bin (i:Fin 3) | unary (i:Fin 3) | msb (one:Bool)
  | count (side:Bool) | index (side:Bool) | remaining | totalIndex
  | ones (b:OnesWire.Bank) | convWork deriving DecidableEq,Repr,Fintype
abbrev Bank:=FiniteFanout.Bank Work 38
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Reg:=Option Bool
inductive Phase | copy (p:FiniteFanout.Phase 17) | pop (i:Fin 4)
  | convert (i:Fin 3) (p:UnaryBinary.Phase) | reverse (b:Bool) (p:ReverseMove.Phase)
  | ones (p:OnesWire.Phase) | done deriving DecidableEq,Repr,Fintype,Inhabited
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def slots:Fin 17→Work:=![.zeroV,.bin 0,.bin 1,.bin 2,.unary 0,.unary 1,.unary 2,.count false,.count true,.index false,.index true,.remaining,.totalIndex,.ones .width,.ones .record,.ones .count,.ones .out]
def route:Fin 17→Fin 38:=![34,34,34,34,36,36,7,17,19,17,19,3,37,34,7,20,7]
theorem slots_inj:Function.Injective slots:=by decide
def popSlot:Fin 4→Work:=![.index false,.index true,.remaining,.totalIndex]
def convSlot (i:Fin 3):UnaryBinary.Bank→Work
 | .count=>.unary i | .word=>.bin i | .work=>.convWork
def revSlot (b:Bool):ReverseMove.Bank→Work
 | .word=>.bin (if b then 2 else 1) | .out=>.msb b
theorem conv_inj (i:Fin 3):Function.Injective (convSlot i):=by intro a b h;cases a <;> cases b <;> first | rfl | cases h
theorem rev_inj (b:Bool):Function.Injective (revSlot b):=by intro a c h;cases a <;> cases c <;> first | rfl | cases h
theorem ones_inj:Function.Injective Work.ones:=fun _ _ h=>Work.ones.inj h
def childLayout {K:Type} (f:K→Work) (hf:Function.Injective f):Layout (fun _:K=>Bool) Alphabet:=
  ⟨⟨fun k=>.child (f k),fun _ _ h=>hf (FiniteFanout.Bank.child.inj h)⟩,fun _=>Equiv.refl Bool⟩
def copyLayout:Layout (@FiniteFanout.Alphabet Work 38) Alphabet:=⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl Bool⟩
def afterPop (i:Fin 4):Phase:=if h:i.val+1<4 then .pop ⟨i.val+1,h⟩ else .convert 0 .next
def afterConvert (i:Fin 3):Phase:=if h:i.val+1<3 then .convert ⟨i.val+1,h⟩ .next else .reverse false .move
def afterReverse (b:Bool):Phase:=if b then .ones .init else .reverse true .move
noncomputable def machine:Phase→Stmt
 | .copy p=>relocate copyLayout Phase.copy (fun _=>.pop 0) (FiniteFanout.machine slots slots_inj route p)
 | .pop i=>.pop (.child (popSlot i)) (fun _ _=>none) (.goto fun _=>afterPop i)
 | .convert i p=>relocate (childLayout (convSlot i) (conv_inj i)) (.convert i) (fun _=>afterConvert i) (UnaryBinary.machine p)
 | .reverse b p=>relocate (childLayout (revSlot b) (rev_inj b)) (.reverse b) (fun _=>afterReverse b) (ReverseMove.machine p)
 | .ones p=>relocate (childLayout Work.ones ones_inj) Phase.ones (fun _=>.done) (OnesWire.machine p)
 | .done=>.halt
def start:Phase:=.copy (.run (LocalRouteCopy.firstPhase 17))
def store (v:Fin 38→ℕ) (s:Work→List Bool):Bank→List Bool:=FiniteFanout.owners s (pool v)
def cfg (p:Option Phase) (v:Fin 38→ℕ) (s:Work→List Bool):Cfg:=⟨p,none,store v s⟩
def copied (v:Fin 38→ℕ):Work→List Bool
 | .zeroV | .bin _=>tok (v 34)
 | .unary i=>tok (v (if i=2 then 7 else 36))
 | .count s | .index s=>tok (v (if s then 19 else 17))
 | .remaining=>tok (v 3) | .totalIndex=>tok (v 37)
 | .ones .width=>tok (v 34)
 | .ones .record | .ones .out=>tok (v 7)
 | .ones .count=>tok (v 20)
 | _=>[]
theorem copy_exact (v:Fin 38→ℕ):
    Ticks (TM2.step machine) (LocalRouteCopy.priceFrom route 0 (pool v)+1)
      (cfg (some start) v (fun _=>[])) (cfg (some (.pop 0)) v (copied v)):=by
  obtain ⟨z,h,hl,hv,hD,hF,hS,hW⟩:=FiniteFanout.encoded_active slots slots_inj route (fun _=>[]) (pool v) (by decide) (fun _=>rfl)
  have he:z.stk=store v (copied v):=by
    funext k
    cases k with
    | source i=>exact hS i
    | work=>exact hW
    | child k=>
      have hd (i:Fin 17):z.stk (.child (slots i))=copied v (slots i):=by rw [hD];fin_cases i <;> rfl
      by_cases hh:∃i,k=slots i
      · obtain ⟨i,rfl⟩:=hh;exact hd i
      · rw [hF k (fun i h=>hh ⟨i,h⟩)]
        cases k with
        | zeroV=>exact False.elim (hh ⟨0,rfl⟩)
        | bin i=>fin_cases i <;> first | exact False.elim (hh ⟨1,rfl⟩) | exact False.elim (hh ⟨2,rfl⟩) | exact False.elim (hh ⟨3,rfl⟩)
        | unary i=>fin_cases i <;> first | exact False.elim (hh ⟨4,rfl⟩) | exact False.elim (hh ⟨5,rfl⟩) | exact False.elim (hh ⟨6,rfl⟩)
        | count s=>cases s <;> first | exact False.elim (hh ⟨7,rfl⟩) | exact False.elim (hh ⟨8,rfl⟩)
        | index s=>cases s <;> first | exact False.elim (hh ⟨9,rfl⟩) | exact False.elim (hh ⟨10,rfl⟩)
        | remaining=>exact False.elim (hh ⟨11,rfl⟩)
        | totalIndex=>exact False.elim (hh ⟨12,rfl⟩)
        | ones b=>cases b <;> first | exact False.elim (hh ⟨13,rfl⟩) | exact False.elim (hh ⟨14,rfl⟩) | exact False.elim (hh ⟨15,rfl⟩) | exact False.elim (hh ⟨16,rfl⟩) | rfl
        | _=>rfl
  have hz:z=⟨some .done,none,store v (copied v)⟩:=by cases z;simp_all
  rw [hz] at h
  have hhalt:TM2.step (FiniteFanout.machine slots slots_inj route) ⟨some .done,none,store v (copied v)⟩=some ⟨none,none,store v (copied v)⟩:=rfl
  obtain ⟨s,hs,hP,_⟩:=halt_to_next copyLayout Phase.copy (fun _=>.pop 0)
    (FiniteFanout.machine slots slots_inj route) machine (fun _=>rfl) (ticks_join h (ticks_one hhalt))
    (b:=cfg (some start) v (fun _=>[])) (by refine ⟨rfl,rfl,?_⟩;funext k;change ((store v (fun _=>[]) k).map id)=_;simp [FiniteFanout.cfg,store])
  have e:s=store v (copied v):=by funext k;have e:=congrFun hP k;change (s k).map id=_ at e;simpa using e
  rw [e] at hs;exact hs

theorem pop_exact (v:Fin 38→ℕ) (s:Work→List Bool) (i:Fin 4):
    Ticks (TM2.step machine) 1 (cfg (some (.pop i)) v s)
      (cfg (some (afterPop i)) v (Function.update s (popSlot i) (s (popSlot i)).tail)):=by
  apply ticks_one
  cases h:s (popSlot i) with
  | nil=>
    simp [TM2.step,TM2.stepAux,machine,cfg,store,FiniteFanout.owners,h]
    funext k;cases k <;> simp [FiniteFanout.owners,Function.update]
  | cons b xs=>
    simp [TM2.step,TM2.stepAux,machine,cfg,store,FiniteFanout.owners,h]
    funext k
    cases k <;> simp [FiniteFanout.owners,Function.update]

/-- Generic exact physical child return. Only child slots are replaced; all
other work and original arithmetic source owners are retained. -/
theorem child_run {K Q:Type} [DecidableEq K] (f:K→Work) (hf:Function.Injective f)
    (tag:Q→Phase) (next:Phase) (child:Q→TM2.Stmt (fun _:K=>Bool) Q Reg)
    (hcode:∀p,machine (tag p)=relocate (childLayout f hf) tag (fun _=>next) (child p))
    (v:Fin 38→ℕ) (s t:Work→List Bool) (p:Q) (a b:K→List Bool) (n:ℕ)
    (hrun:Ticks (TM2.step child) n ⟨some p,none,a⟩ ⟨none,none,b⟩)
    (hin:∀k,s (f k)=a k) (hout:∀k,t (f k)=b k)
    (hframe:∀j,(∀k,j≠f k)→t j=s j):
    Ticks (TM2.step machine) n (cfg (some (tag p)) v s) (cfg (some next) v t):=by
  obtain ⟨z,hz,hp,hf'⟩:=halt_to_next (childLayout f hf) tag (fun _=>next) child machine hcode hrun
    (b:=cfg (some (tag p)) v s) (by
      refine ⟨rfl,rfl,?_⟩;funext k;change (s (f k)).map id=a k;simpa using hin k)
  have he:z=store v t:=by
    funext j;cases j with
    | source i=>exact hf' _ (by intro k h;cases h)
    | work=>exact hf' _ (by intro k h;cases h)
    | child j=>
      by_cases hj:∃k,j=f k
      · obtain ⟨k,rfl⟩:=hj;have h:=congrFun hp k;change (z (.child (f k))).map id=b k at h
        simpa [store,FiniteFanout.owners,hout k] using h
      · rw [hf' _ (by intro k h;exact hj ⟨k,FiniteFanout.Bank.child.inj h⟩)]
        exact (hframe j (fun k h=>hj ⟨k,h⟩)).symm
  rw [he] at hz;exact hz

def popOut (i:Fin 4) (s:Work→List Bool):Work→List Bool:=Function.update s (popSlot i) (s (popSlot i)).tail
def popped (v:Fin 38→ℕ):Work→List Bool:=popOut 3 (popOut 2 (popOut 1 (popOut 0 (copied v))))
def convOut (i:Fin 3) (s:Work→List Bool) (w n:ℕ):Work→List Bool:=
  Function.update (Function.update s (.unary i) []) (.bin i) (bits w n)
theorem conv_exact (v:Fin 38→ℕ) (s:Work→List Bool) (i:Fin 3) (w n:ℕ)
    (hc:s (.unary i)=tok n) (hw:s (.bin i)=bits w 0) (hs:s .convWork=[]) (hf:n<2^w):
    Ticks (TM2.step machine) (n*(2*w+3)+2)
      (cfg (some (.convert i .next)) v s) (cfg (some (afterConvert i)) v (convOut i s w n)):=by
  have ht:=UnaryBinary.convert_run w 0 (tok n) none (by simpa [tok] using hf)
  simp only [tok,List.length_replicate,Nat.zero_add] at ht
  apply child_run (convSlot i) (conv_inj i) (.convert i) (afterConvert i) UnaryBinary.machine (fun _=>rfl) v s (convOut i s w n) .next _ _ _ ht
  · intro k;cases k <;> simpa [convSlot,UnaryBinary.owners] using (show s _=_ from by first | exact hc | exact hw | exact hs)
  · intro k;cases k <;> simp [convOut,convSlot,UnaryBinary.owners,hs]
  · intro j hj
    have h1:j≠.unary i:=hj .count
    have h2:j≠.bin i:=hj .word
    simp [convOut,Function.update_of_ne h1,Function.update_of_ne h2]
def revOut (b:Bool) (s:Work→List Bool):Work→List Bool:=
  Function.update (Function.update s (revSlot b .word) []) (.msb b) ((s (revSlot b .word)).reverse)
theorem reverse_exact (v:Fin 38→ℕ) (s:Work→List Bool) (b:Bool) (h:s (.msb b)=[]):
    Ticks (TM2.step machine) ((s (revSlot b .word)).length+2)
      (cfg (some (.reverse b .move)) v s) (cfg (some (afterReverse b)) v (revOut b s)):=by
  have ht:=ReverseMove.encoded (s (revSlot b .word)) [] none
  simp only [List.append_nil] at ht
  apply child_run (revSlot b) (rev_inj b) (.reverse b) (afterReverse b) ReverseMove.machine (fun _=>rfl) v s (revOut b s) .move _ _ _ ht
  · intro k;cases k <;> simp [revSlot,ReverseMove.owners,h]
  · intro k;cases k <;> cases b <;> simp [revOut,revSlot,ReverseMove.owners]
  · intro j hj
    have h1:j≠revSlot b .word:=hj .word
    have h2:j≠.msb b:=hj .out
    simp [revOut,Function.update_of_ne h1,Function.update_of_ne h2]
def onesOut (s:Work→List Bool) (w J:ℕ):Work→List Bool
 | .ones b=>(OnesWire.output w J).stk b
 | k=>s k
theorem ones_exact (v:Fin 38→ℕ) (s:Work→List Bool) (w J:ℕ) (hw:0<w)
    (hin:∀j,s (.ones j)=(OnesWire.input w J).stk j):
    Ticks (TM2.step machine) (2*w+2+J*(2*(OnesWire.oneRecord w).length+4)+2)
      (cfg (some (.ones .init)) v s) (cfg (some .done) v (onesOut s w J)):=by
  apply child_run Work.ones ones_inj Phase.ones .done OnesWire.machine (fun _=>rfl) v s (onesOut s w J) .init _ _ _ (OnesWire.encoded w J hw)
  · exact hin
  · intro k;rfl
  · intro j hj;cases j with
    | ones j=>exact (hj j rfl).elim
    | _=>rfl
def converted (v:Fin 38→ℕ):Work→List Bool:=
  convOut 2 (convOut 1 (convOut 0 (popped v) (v 34) (v 36)) (v 34) (v 36)) (v 34) 1
def reversed (v:Fin 38→ℕ):Work→List Bool:=revOut true (revOut false (converted v))
def completed (v:Fin 38→ℕ):Work→List Bool:=onesOut (reversed v) (v 34) (v 20)
def price (v:Fin 38→ℕ):ℕ:=LocalRouteCopy.priceFrom route 0 (pool v)+1+4+
    2*(v 36*(2*v 34+3)+2)+(2*v 34+3+2)+2*(v 34+2)+
    (2*v 34+2+v 20*(2*(OnesWire.oneRecord (v 34)).length+4)+2)+1
theorem encoded (v:Fin 38→ℕ) (hone:v 7=1) (hfit:v 36<2^(v 34)) (hw:0<v 34):
    Ticks (TM2.step machine) (price v) (cfg (some start) v (fun _=>[])) (cfg none v (completed v)):=by
  have h0:=copy_exact v
  have hp0:=pop_exact v (copied v) 0
  have hp1:=pop_exact v (popOut 0 (copied v)) 1
  have hp2:=pop_exact v (popOut 1 (popOut 0 (copied v))) 2
  have hp3:=pop_exact v (popOut 2 (popOut 1 (popOut 0 (copied v)))) 3
  have hP:Ticks (TM2.step machine) 4 (cfg (some (.pop 0)) v (copied v)) (cfg (some (.convert 0 .next)) v (popped v)):=ticks_join (ticks_join hp0 hp1) (ticks_join hp2 hp3)
  have h1:1<2^(v 34):=by exact Nat.one_lt_pow (by omega) (by omega)
  let s0:=popped v
  let s1:=convOut 0 s0 (v 34) (v 36)
  let s2:=convOut 1 s1 (v 34) (v 36)
  have hc0:=conv_exact v s0 0 (v 34) (v 36) rfl (by change tok (v 34)=bits (v 34) 0;rw [OnesWire.bits_zero_word];rfl) rfl hfit
  have hc1:=conv_exact v s1 1 (v 34) (v 36) rfl (by change tok (v 34)=bits (v 34) 0;rw [OnesWire.bits_zero_word];rfl) rfl hfit
  have hc2:=conv_exact v s2 2 (v 34) 1 (by change tok (v 7)=tok 1;rw [hone]) (by change tok (v 34)=bits (v 34) 0;rw [OnesWire.bits_zero_word];rfl) rfl h1
  have hr0:=reverse_exact v (converted v) false rfl
  have hr1:=reverse_exact v (revOut false (converted v)) true rfl
  have hr0len:(converted v (revSlot false .word)).length=v 34:=by change (bits (v 34) (v 36)).length=v 34;exact bits_length _ _
  have hr1len:((revOut false (converted v)) (revSlot true .word)).length=v 34:=by change (bits (v 34) 1).length=v 34;exact bits_length _ _
  rw [hr0len] at hr0
  rw [hr1len] at hr1
  have ho:=ones_exact v (reversed v) (v 34) (v 20) hw (by
    intro j;cases j with
    | record => change tok (v 7)=[false];rw [hone];rfl
    | out => change tok (v 7)=[false];rw [hone];rfl
    | _=>rfl)
  have hh:Ticks (TM2.step machine) 1 (cfg (some .done) v (completed v)) (cfg none v (completed v)):=ticks_one rfl
  have hc:=ticks_join (ticks_join hc0 hc1) hc2
  have hr:=ticks_join hr0 hr1
  have ht:=ticks_join (ticks_join (ticks_join h0 hP) hc) (ticks_join hr (ticks_join ho hh))
  have he:price v=(LocalRouteCopy.priceFrom route 0 (pool v)+1+4+(v 36*(2*v 34+3)+2+(v 36*(2*v 34+3)+2)+(1*(2*v 34+3)+2)))+
    (v 34+2+(v 34+2)+(2*v 34+2+v 20*(2*(OnesWire.oneRecord (v 34)).length+4)+2)+1):=by unfold price;omega
  rw [he]
  exact ht

theorem source_preserved (v:Fin 38→ℕ) (i:Fin 38):store v (completed v) (.source i)=tok (v i):=rfl
theorem scalar_zero (v:Fin 38→ℕ):completed v .zeroV=tok (v 34):=by
  rfl
theorem scalar_counts (v:Fin 38→ℕ) (b:Bool):completed v (.count b)=tok (v (if b then 19 else 17)):=by
  cases b <;> rfl
theorem scalar_indices (v:Fin 38→ℕ) (b:Bool):completed v (.index b)=tok (v (if b then 19 else 17)-1):=by
  cases b <;> change (tok _).tail=tok (_-1) <;> simp [tok]
theorem scalar_remaining (v:Fin 38→ℕ):completed v .remaining=tok (v 3-1):=by
  change (tok _).tail=tok (_-1)
  simp [tok]
theorem scalar_totalIndex (v:Fin 38→ℕ):completed v .totalIndex=tok (v 37-1):=by
  change (tok _).tail=tok (_-1)
  simp [tok]
theorem scalar_gk (v:Fin 38→ℕ):completed v (.bin 0)=bits (v 34) (v 36):=by
  rfl
theorem scalar_msb (v:Fin 38→ℕ) (b:Bool):completed v (.msb b)=(bits (v 34) (if b then 1 else v 36)).reverse:=by
  cases b <;> rfl
theorem scalar_den (v:Fin 38→ℕ) (hw:0<v 34):completed v (.ones .out)=MultiplierProduct.wire (v 34) (List.replicate (v 20) 1):=by
  exact OnesWire.wire_source _ _ hw
theorem source_run (R C N B g k:ℕ) (hR:0<R):
    let v:=DescriptorArithmeticCircuit.values R C N B g k
    Ticks (TM2.step machine) (price v) (cfg (some start) v (fun _=>[])) (cfg none v (completed v)):=by
  intro v
  have h7:v 7=1:=by simp [v,DescriptorArithmeticCircuit.values_exact,DescriptorArithmeticCircuit.expected]
  have hV:v 34=PrefixSelect.integerCandidateWidth R C N B g k:=(DescriptorArithmeticCircuit.exact_widths R C N B g k).2.2.1
  have hgk:v 36=g*k:=(DescriptorArithmeticCircuit.exact_widths R C N B g k).2.2.2.2.2.1
  have hpos:0<v 34:=by rw [hV];unfold PrefixSelect.integerCandidateWidth clearedWidth;omega
  have hfit:v 36<2^(v 34):=by
    rw [hgk,hV]
    have hS:g*k≤2^(g+k):=by rw [pow_add];exact Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_two_pow_self (n:=g))) (Nat.le_of_lt (Nat.lt_two_pow_self (n:=k)))
    have hcnt:1≤RawArgmax.termCount R C N B:=by unfold RawArgmax.termCount;have H:=Nat.mul_le_mul_left R (show 1≤1+B*B*N*N by omega);omega
    have hP:g+k<PrefixSelect.integerCandidateWidth R C N B g k:=by
      have hmul:=Nat.mul_le_mul_right (RawScoreLoop.integerWidth R C N B g k) hcnt
      unfold PrefixSelect.integerCandidateWidth clearedWidth RawScoreLoop.integerWidth signedTermWidth at *
      omega
    exact hS.trans_lt (Nat.pow_lt_pow_right (by decide) hP)
  exact encoded v h7 hfit hpos

open Turing.TM2to1
open CountedTapeShuttle (TapeCfg)
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | copy p=>rw [machine,relocate_calls];exact (FiniteFanout.calls _ _ _ p).trans (by decide)
  | convert i p=>rw [machine,relocate_calls];exact (UnaryBinary.stack_calls p).trans (by decide)
  | reverse b p=>rw [machine,relocate_calls];exact (ReverseMove.stack_calls p).trans (by decide)
  | ones p=>rw [machine,relocate_calls];exact OnesWire.stack_calls p
  | _=>simp [machine,stackCalls]
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
def priceP (X:ℕ):ℕ:=17*(2*X+4)+1+1+4+2*(X*(2*X+3)+2)+(2*X+3+2)+2*(X+2)+
  (2*X+2+X*(2*(2*X+4)+4)+2)+1
theorem price_bound (v:Fin 38→ℕ) (X:ℕ) (hv:∀i,v i≤X):price v≤priceP X:=by
  have h:=DescriptorTupleEmit.fanout_bound route 0 (pool v) X (by intro i;simpa [pool,tok] using hv i)
  have hw:=hv 34
  have hg:=hv 36
  have ht:=hv 20
  have hr:(OnesWire.oneRecord (v 34)).length≤2*X+4:=by rw [OnesWire.record_length];omega
  unfold price priceP
  gcongr;simpa using h
theorem initial_bound (v:Fin 38→ℕ) (X:ℕ) (hv:∀i,v i≤X):Bounded (cfg (some start) v (fun _=>[])).stk X:=by
  intro b;cases b with
  | source i=>simpa [cfg,store,FiniteFanout.owners,pool,tok] using hv i
  | _=>exact Nat.zero_le _
def tapeP (X:ℕ):ℕ:=let t:=priceP X;t*(1+4*(2*(X+4*t)+3))
theorem encoded_source_one_tape (R C N B g k:ℕ) (hR:0<R):
    let v:=DescriptorArithmeticCircuit.values R C N B g k
    let X:=DescriptorContextProvision.poolP R C N B g k
    ∃ z:TapeCfg Alphabet Phase Reg,∃ t≤tapeP X,TrCfg (cfg none v (completed v)) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape X (cfg (some start) v (fun _=>[]))) z:=by
  intro v X
  have h:=source_run R C N B g k hR
  have hv:=DescriptorContextProvision.source_pool_bound R C N B g k
  have hi:=initial_bound v X hv
  have hb:=price_bound v X hv
  obtain ⟨z,t,ht,hrel,htrace⟩:=translate_run _ h (packedTape_related _ _ hi) _ 4 hi stack_calls
  refine ⟨z,t,ht.trans ?_,hrel,htrace⟩
  unfold tapeP
  rw [Nat.mul_comm (price v) 4]
  change price v*(1+4*(2*(X+4*price v)+3))≤priceP X*(1+4*(2*(X+4*priceP X)+3))
  gcongr
end SharpSparseBases.Algorithm.Binary.DescriptorScalarProvision
