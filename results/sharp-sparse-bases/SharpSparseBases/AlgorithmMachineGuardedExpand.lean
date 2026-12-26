module
public import SharpSparseBases.AlgorithmMachineBinaryUnaryCount
public import SharpSparseBases.AlgorithmMachineCopyWord
public import SharpSparseBases.AlgorithmMachineStackLinker
public import SharpSparseBases.AlgorithmMachineProductTape
import Mathlib.Tactic

/-! Actual size/coordinate expansion on the small-size branch. The binary
word is physically copied and restored before unary conversion; the
guard N≤m^(2h) bounds the output and time for every size/rank ≤N.
This is a reusable single-field expansion, not an assumed whole-table
decoder. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GuardedExpand
open Turing StackLinker Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
inductive Bank | copy (k:CopyWord.Bank) | count | work
deriving DecidableEq,Repr,Fintype
inductive Phase | copy (q:CopyWord.Phase) | count (q:BinaryUnaryCount.Phase) | done
deriving DecidableEq,Repr,Fintype
instance : Inhabited Phase:=⟨.copy (.read true)⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def copyLayout:Layout CopyWord.Alphabet Alphabet:=⟨⟨Bank.copy,fun _ _ h=>Bank.copy.inj h⟩,fun _=>Equiv.refl Bool⟩
def countSlot:BinaryUnaryCount.Bank→Bank | .word=>.copy .reverseCopy | .count=>.count | .work=>.work
def countLayout:Layout BinaryUnaryCount.Alphabet Alphabet:=
  ⟨⟨countSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine : Phase→Stmt
  | .copy q=>relocate copyLayout Phase.copy (fun _=>.count .next) (CopyWord.machine q)
  | .count q=>relocate countLayout Phase.count (fun _=>.done) (BinaryUnaryCount.machine q)
  | .done=>.halt

def owners (word rev count:List Bool):Bank→List Bool
  | .copy k=>CopyWord.owners word [] rev [] k
  | .count=>count | .work=>[]
def cfg (q:Option Phase) (r:Register) (word rev count:List Bool):Cfg:=⟨q,r,owners word rev count⟩
def input (w x:ℕ):Cfg:=cfg (some (.copy (.read true))) none (bits w x) [] []
def output (w x:ℕ):Cfg:=cfg none none (bits w x) [] (List.replicate x true)
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | copy q=>rw [machine,relocate_calls];exact CopyWord.stack_calls q
  | count q=>rw [machine,relocate_calls];exact BinaryUnaryCount.stack_calls q
  | done=>decide

theorem copyRun (w x:ℕ):
    Ticks (TM2.step machine) (2*w+3) (input w x)
      (cfg (some (.count .next)) none (bits w x) (bits w x).reverse []) := by
  have h:=CopyWord.encoded_reverse_copy (bits w x) none
  simp only [bits_length] at h
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next copyLayout Phase.copy (fun _=>.count .next) CopyWord.machine machine (fun _=>rfl)
    h (b:=input w x) (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl)
  have he:u=owners (bits w x) (bits w x).reverse []:=by
    funext k
    cases k with
    | copy k=>have hh:=congrFun hp k;change List.map id (u (.copy k))=_ at hh;rw [List.map_id] at hh;exact hh
    | count=>exact hf _ (fun j h=>by cases h)
    | work=>exact hf _ (fun j h=>by cases h)
  rw [he] at hu
  exact hu

theorem countRun (w x:ℕ) (hx:x<2^w):
    ∃ t≤w*(3*x+4)+2,Ticks (TM2.step machine) t
      (cfg (some (.count .next)) none (bits w x) (bits w x).reverse [])
      (cfg (some .done) none (bits w x) [] (List.replicate x true)) := by
  obtain ⟨t,ht,h⟩:=BinaryUnaryCount.encoded_count w x hx
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next countLayout Phase.count (fun _=>.done) BinaryUnaryCount.machine machine (fun _=>rfl)
    h (b:=cfg (some (.count .next)) none (bits w x) (bits w x).reverse []) (by
      refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl)
  have he:u=owners (bits w x) [] (List.replicate x true):=by
    funext k
    cases k with
    | copy k=>
      cases k with
      | reverseCopy=>have hh:=congrFun hp BinaryUnaryCount.Bank.word;change List.map id (u (.copy .reverseCopy))=_ at hh;rw [List.map_id] at hh;exact hh
      | _=>apply hf;intro j;cases j <;> simp [countLayout,countSlot]
    | count=>have hh:=congrFun hp BinaryUnaryCount.Bank.count;change List.map id (u .count)=_ at hh;rw [List.map_id] at hh;exact hh
    | work=>have hh:=congrFun hp BinaryUnaryCount.Bank.work;change List.map id (u .work)=_ at hh;rw [List.map_id] at hh;exact hh
  rw [he] at hu
  exact ⟨t,ht,hu⟩

def price (w x:ℕ):ℕ:=2*w+3+w*(3*x+4)+3
theorem encoded_expansion (w x:ℕ) (hx:x<2^w):
    ∃ t≤price w x,Ticks (TM2.step machine) t (input w x) (output w x):=by
  obtain ⟨t,ht,h2⟩:=countRun w x hx
  refine ⟨2*w+3+t+1,by unfold price;omega,ticks_join (ticks_join (copyRun w x) h2) (ticks_one rfl)⟩

def guardedPrice (w h m:ℕ):ℕ:=price w (m^(2*h))
theorem encoded_small (w h m N x:ℕ) (hx:x<2^w) (hsmall:N≤m^(2*h)) (hcoord:x≤N):
    ∃ t≤guardedPrice w h m,Ticks (TM2.step machine) t (input w x) (output w x):=by
  obtain ⟨t,ht,hT⟩:=encoded_expansion w x hx
  refine ⟨t,ht.trans ?_,hT⟩
  unfold guardedPrice price
  gcongr
  exact hcoord.trans hsmall

private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial

theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

theorem input_bound (w x:ℕ):Bounded (input w x).stk w:=by
  intro k
  cases k with
  | copy k=>cases k <;> simp [input,cfg,owners,CopyWord.owners,bits_length]
  | _=>simp [input,cfg,owners]

def ordinaryClock (w h m:ℕ):ℕ:=let n:=guardedPrice w h m;n*(1+3*(2*(w+3*n)+3))
theorem encoded_small_one_tape (w h m N x:ℕ) (hx:x<2^w) (hsmall:N≤m^(2*h)) (hcoord:x≤N):
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤ordinaryClock w h m,
      TrCfg (output w x) z ∧ Ticks (TM1.step (tr machine)) t (packedTape w (input w x)) z:=by
  obtain ⟨n,hn,h⟩:=encoded_small w h m N x hx hsmall hcoord
  have hb:=input_bound w x
  obtain ⟨z,t,ht,hr,hs⟩:=translate_run machine h (packedTape_related _ _ hb) _ 3 hb stack_calls
  exact ⟨z,t,ht.trans (by unfold ordinaryClock;exact Nat.mul_le_mul hn (by omega)),hr,hs⟩
end SharpSparseBases.Algorithm.Binary.GuardedExpand
