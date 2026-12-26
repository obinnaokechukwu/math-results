module
public import SharpSparseBases.AlgorithmMachineFixedPower
public import SharpSparseBases.AlgorithmMachineBinaryLog
public import SharpSparseBases.AlgorithmMachineRatioLog
public import SharpSparseBases.AlgorithmMachineUnaryBinary
public import SharpSparseBases.AlgorithmAuxiliaryWeight
import Mathlib.Tactic

/-! Actual auxiliary integer weight pipeline: floor log₂(N), unary-to-binary
conversion, two literal retained-factor power loops, and exact comparison/
doubling floor log of their ratio. No precomputed logarithm or power word. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AuxiliaryWeightMachine
open Turing StackLinker Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

inductive Bank | log (k:BinaryLog.Bank) | unaryWork | power (den:Bool) (k:FixedPower.Bank) | ratio (k:RatioLog.Bank)
deriving DecidableEq,Repr,Fintype
inductive Phase | log (q:BinaryLog.Phase) | unary (q:UnaryBinary.Phase) | power (den:Bool) (q:FixedPower.Phase) | ratio (q:RatioLog.Phase) | done
deriving DecidableEq,Repr
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register

def logLayout:Layout BinaryLog.Alphabet Alphabet:=⟨⟨Bank.log,fun _ _ h=>Bank.log.inj h⟩,fun _=>Equiv.refl Bool⟩
def powSlot (den:Bool) (k:FixedPower.Bank):Bank:=
  if !den && decide (k=FixedPower.result) then .log .input else .power den k
set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
def powLayout (den:Bool):Layout FixedPower.Alphabet Alphabet:=
  ⟨⟨powSlot den,by intro a b h;cases den <;> cases a <;> cases b <;>
    first | exact (Bank.power.inj h).2 | (rename_i i j;cases i <;> cases j <;> first | rfl | cases h) | (rename_i i;cases i <;> cases h)⟩,fun _=>Equiv.refl Bool⟩
def unarySlot:UnaryBinary.Bank→Bank
  | .count=>.log .count | .word=>.power false (.inl .factor) | .work=>.unaryWork
def unaryLayout:Layout UnaryBinary.Alphabet Alphabet:=
  ⟨⟨unarySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def ratioSlot : RatioLog.Bank→Bank
  | .cmp .left=>.log .input
  | .cmp .right=>.power true FixedPower.result
  | k=>.ratio k
set_option linter.unreachableTactic false in
def ratioLayout:Layout RatioLog.Alphabet Alphabet:=
  ⟨⟨ratioSlot,by intro a b h;cases a <;> cases b <;> first | rfl | (rename_i i j;cases i <;> cases j <;> first | rfl | cases h) | (rename_i i;cases i <;> cases h)⟩,fun _=>Equiv.refl Bool⟩
def nextPow (den:Bool):Phase:=if den then .ratio (.cmp true (.left false)) else .power true .initial
def machine : Phase→Stmt
  | .log q=>relocate logLayout Phase.log (fun _=>.unary .next) (BinaryLog.machine q)
  | .unary q=>relocate unaryLayout Phase.unary (fun _=>.power false .initial) (UnaryBinary.machine q)
  | .power den q=>relocate (powLayout den) (Phase.power den) (fun _=>nextPow den) (FixedPower.machine q)
  | .ratio q=>relocate ratioLayout Phase.ratio (fun _=>.done) (RatioLog.machine q)
  | .done=>.halt

def owners (N lc:List Bool) (lp mp:FixedPower.Bank→List Bool) (c:List Bool):Bank→List Bool
  | .log k=>BinaryLog.owners N [] [] lc k
  | .unaryWork=>[]
  | .power false k=>if k=FixedPower.result then [] else lp k
  | .power true k=>mp k
  | .ratio .count=>c
  | .ratio _=>[]

def cfg (p:Option Phase) (reg:Register) (N lc:List Bool) (lp mp:FixedPower.Bank→List Bool) (c:List Bool):Cfg:=
  ⟨p,reg,owners N lc lp mp c⟩

theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | log q=>rw [machine,relocate_calls];exact BinaryLog.stack_calls q
  | unary q=>rw [machine,relocate_calls];exact (UnaryBinary.stack_calls q).trans (by decide)
  | power den q=>rw [machine,relocate_calls];exact (FixedPower.stack_calls q).trans (by decide)
  | ratio q=>rw [machine,relocate_calls];exact (RatioLog.stack_calls q).trans (by decide)
  | done=>decide

theorem liftExact {K P:Type} [DecidableEq K] (e:Layout (fun _:K=>Bool) Alphabet) (tag:P→Phase) (finish:Register→Phase)
    (child:P→TM2.Stmt (fun _:K=>Bool) P Register) (hcode:∀q,machine (tag q)=relocate e tag finish (child q))
    {n:ℕ} {a:TM2.Cfg (fun _:K=>Bool) P Register} {r:Register} {u:K→List Bool}
    (h:Ticks (TM2.step child) n a ⟨none,r,u⟩)
    {s t:Bank→List Bool} {q:P} (hs:Related e tag finish a ⟨some (tag q),a.var,s⟩)
    (hp:project e t=u) (hf:∀ j,(∀ k,j≠e.slot k)→t j=s j):
    Ticks (TM2.step machine) n ⟨some (tag q),a.var,s⟩ ⟨some (finish r),r,t⟩ := by
  obtain ⟨v,hv,hproj,hframe⟩:=halt_to_next e tag finish child machine hcode h hs
  have he:v=t:=by
    funext j
    by_cases hslot:∃k,j=e.slot k
    · obtain ⟨k,rfl⟩:=hslot
      have hh:List.map (e.symbols k).symm (v (e.slot k))=List.map (e.symbols k).symm (t (e.slot k)):=
        (congrFun hproj k).trans (congrFun hp k).symm
      have hm:=congrArg (List.map (e.symbols k)) hh
      simpa [List.map_map,Function.comp_def] using hm
    · have hn:∀k,j≠e.slot k:=fun k hk=>hslot ⟨k,hk⟩
      exact (hframe j hn).trans (hf j hn).symm
  rw [he] at hv
  exact hv

def input (w h N m:ℕ):Cfg:=
  cfg (some (.log .reverse)) none (bits w N) [] (FixedPower.input w N 0 h).stk (FixedPower.input w 1 m h).stk []

theorem logRun (w h N m:ℕ) (hN:N<2^w):
    Ticks (TM2.step machine) (3*w+4) (input w h N m)
      (cfg (some (.unary .next)) none (bits w N) (List.replicate (Nat.log 2 N) false)
        (FixedPower.input w N 0 h).stk (FixedPower.input w 1 m h).stk []):=by
  have h:=BinaryLog.encoded_log w N hN
  apply liftExact logLayout Phase.log (fun _=>.unary .next) BinaryLog.machine (fun _=>rfl) h
  · exact ⟨rfl,rfl,by funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl⟩
  · funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · intro j hj
    cases j with
    | log k=>exact (hj k rfl).elim
    | power b k=>cases b <;> rfl
    | ratio k=>cases k <;> rfl
    | unaryWork=>rfl

theorem unaryRun (w h N m:ℕ) (hl:Nat.log 2 N<2^w):
    Ticks (TM2.step machine) (Nat.log 2 N*(2*w+3)+2)
      (cfg (some (.unary .next)) none (bits w N) (List.replicate (Nat.log 2 N) false)
        (FixedPower.input w N 0 h).stk (FixedPower.input w 1 m h).stk [])
      (cfg (some (.power false .initial)) none (bits w N) []
        (FixedPower.input w N (Nat.log 2 N) h).stk (FixedPower.input w 1 m h).stk []):=by
  have h:=UnaryBinary.convert_run w 0 (List.replicate (Nat.log 2 N) false) none (by simpa using hl)
  simp only [List.length_replicate,zero_add] at h
  apply liftExact unaryLayout Phase.unary (fun _=>.power false .initial) UnaryBinary.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩
    funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · intro j hj
    cases j with
    | log k=>cases k <;> first | rfl | exact (hj .count rfl).elim
    | unaryWork=>exact (hj .work rfl).elim
    | power den k=>
      cases den <;> cases k with
      | inl k=>cases k <;> first | rfl | exact (hj .word rfl).elim
      | inr b=>cases b <;> rfl
    | ratio k=>cases k <;> rfl

def num (h N:ℕ):ℕ:=N*(Nat.log 2 N)^h
def den (h m:ℕ):ℕ:=m^h

theorem numeratorRun (w h N m:ℕ) (hN:N<2^w) (hl:Nat.log 2 N<2^w) (hpos:0<Nat.log 2 N) (hfit:num h N<2^w):
    ∃ t≤FixedPower.clock w h,Ticks (TM2.step machine) t
      (cfg (some (.power false .initial)) none (bits w N) []
        (FixedPower.input w N (Nat.log 2 N) h).stk (FixedPower.input w 1 m h).stk [])
      (cfg (some (.power true .initial)) none (bits w (num h N)) []
        (FixedPower.output w (num h N) (Nat.log 2 N)).stk (FixedPower.input w 1 m h).stk []):=by
  obtain ⟨t,ht,hT⟩:=FixedPower.encoded_power w N (Nat.log 2 N) h hN hl hpos hfit
  refine ⟨t,ht,?_⟩
  apply liftExact (powLayout false) (Phase.power false) (fun _=>nextPow false) FixedPower.machine (fun _=>rfl) hT
  · refine ⟨rfl,rfl,?_⟩
    funext k;change List.map id _=_;rw [List.map_id];cases k with | inl k=>cases k <;> rfl | inr b=>cases b <;> rfl
  · funext k;change List.map id _=_;rw [List.map_id];cases k with | inl k=>cases k <;> rfl | inr b=>cases b <;> rfl
  · intro j hj
    cases j with
    | log k=>cases k <;> first | rfl | exact (hj FixedPower.result rfl).elim
    | power den k=>
      cases den
      · cases k with
        | inl k=>exact (hj (.inl k) rfl).elim
        | inr b=>
          cases b
          · exact (hj (.inr false) rfl).elim
          · rfl
      · rfl
    | ratio k=>cases k <;> rfl
    | unaryWork=>rfl

theorem denominatorRun (w h N m:ℕ) (hw:0<w) (hm:m<2^w) (hpos:0<m) (hfit:den h m<2^w):
    ∃ t≤FixedPower.clock w h,Ticks (TM2.step machine) t
      (cfg (some (.power true .initial)) none (bits w (num h N)) []
        (FixedPower.output w (num h N) (Nat.log 2 N)).stk (FixedPower.input w 1 m h).stk [])
      (cfg (some (.ratio (.cmp true (.left false)))) none (bits w (num h N)) []
        (FixedPower.output w (num h N) (Nat.log 2 N)).stk (FixedPower.output w (den h m) m).stk []):=by
  obtain ⟨t,ht,hT⟩:=FixedPower.encoded_power w 1 m h (one_lt_pow₀ (by decide : 1<(2:ℕ)) (by omega)) hm hpos (by simpa [den] using hfit)
  simp only [one_mul] at hT
  refine ⟨t,ht,?_⟩
  apply liftExact (powLayout true) (Phase.power true) (fun _=>nextPow true) FixedPower.machine (fun _=>rfl) hT
  · refine ⟨rfl,rfl,?_⟩
    funext k;change List.map id _=_;rw [List.map_id];rfl
  · funext k;change List.map id _=_;rw [List.map_id];rfl
  · intro j hj;cases j with
    | power den k=>cases den <;> first | rfl | exact (hj k rfl).elim
    | ratio k=>cases k <;> rfl
    | _=>rfl

def finalDen (h N m:ℕ):ℕ:=
  if den h m≤num h N then den h m*2^(Nat.log 2 (num h N/den h m)+1) else den h m

def output (w h N m:ℕ):Cfg:=
  cfg none none (bits w (num h N)) [] (FixedPower.output w (num h N) (Nat.log 2 N)).stk
    (FixedPower.output w (finalDen h N m) m).stk (List.replicate (Algorithm.auxiliaryWeight h N m) false)

theorem ratioRun (w h N m:ℕ) (hw:0<w) (ha:2*num h N<2^w) (hb:den h m<2^w) (hpos:0<m):
    ∃ t≤(w+1)*RatioLog.hitClock w+4*w+8,Ticks (TM2.step machine) t
      (cfg (some (.ratio (.cmp true (.left false)))) none (bits w (num h N)) []
        (FixedPower.output w (num h N) (Nat.log 2 N)).stk (FixedPower.output w (den h m) m).stk [])
      (output w h N m):=by
  obtain ⟨t,ht,hT⟩:=RatioLog.encoded_ratio_log w (num h N) (den h m) ha hb (by unfold den;positivity) hw
  let lp:=(FixedPower.output w (num h N) (Nat.log 2 N)).stk
  let mp:=(FixedPower.output w (den h m) m).stk
  let mp':=(FixedPower.output w (finalDen h N m) m).stk
  let c:=List.replicate (Algorithm.auxiliaryWeight h N m) false
  have hrun:Ticks (TM2.step machine) t
      (cfg (some (.ratio (.cmp true (.left false)))) none (bits w (num h N)) [] lp mp [])
      (cfg (some .done) none (bits w (num h N)) [] lp mp' c):=by
    apply liftExact ratioLayout Phase.ratio (fun _=>.done) RatioLog.machine (fun _=>rfl) hT
    · refine ⟨rfl,rfl,?_⟩
      funext k;change List.map id _=_;rw [List.map_id]
      cases k with | cmp k=>cases k <;> rfl | count=>rfl
    · funext k;change List.map id _=_;rw [List.map_id]
      cases k with | cmp k=>cases k <;> rfl | count=>rfl
    · intro j hj
      cases j with
      | power den k=>
        cases den
        · rfl
        · cases k with
          | inr b=>cases b <;> first | rfl | exact (hj (.cmp .right) rfl).elim
          | inl k=>cases k <;> rfl
      | ratio k=>cases k <;> first | rfl | exact (hj .count rfl).elim
      | _=>rfl
  exact ⟨t+1,by omega,ticks_join hrun (ticks_one rfl)⟩

def clock (w h N:ℕ):ℕ:=3*w+4+Nat.log 2 N*(2*w+3)+2+2*FixedPower.clock w h+((w+1)*RatioLog.hitClock w+4*w+8)

theorem encoded_weight (w h N m:ℕ) (hw:0<w) (hN:N<2^w) (hl:Nat.log 2 N<2^w) (hlp:0<Nat.log 2 N)
    (hm:m<2^w) (hmp:0<m) (ha:2*num h N<2^w) (hb:den h m<2^w):
    ∃ t≤clock w h N,Ticks (TM2.step machine) t (input w h N m) (output w h N m):=by
  have h1:=logRun w h N m hN
  have h2:=unaryRun w h N m hl
  obtain ⟨a,ha',h3⟩:=numeratorRun w h N m hN hl hlp (by omega)
  obtain ⟨b,hb',h4⟩:=denominatorRun w h N m hw hm hmp hb
  obtain ⟨c,hc,h5⟩:=ratioRun w h N m hw ha hb hmp
  refine ⟨(3*w+4)+(Nat.log 2 N*(2*w+3)+2)+a+b+c,?_,ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5⟩
  unfold clock;omega

end SharpSparseBases.Algorithm.Binary.AuxiliaryWeightMachine
