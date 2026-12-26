module
public import SharpSparseBases.AlgorithmMachineGuardedExpand
import Mathlib.Tactic

/-! Actual fixed-arity guarded expansion of raw binary size fields. Each
physical binary owner is retained, its unary count output in a separate
owner. No large-alphabet allocation is performed before the size guard. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ExpandFields
open Turing StackLinker Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
inductive Bank (K:ℕ) | word (i:Fin K) | unary (i:Fin K) | temp (k:GuardedExpand.Bank)
deriving DecidableEq,Repr,Fintype
inductive Phase (K:ℕ) | field (i:Fin K) (q:GuardedExpand.Phase) | done
deriving DecidableEq,Repr,Fintype
instance (K:ℕ):Inhabited (Phase K):=⟨.done⟩
abbrev Alphabet (K:ℕ) (_:Bank K):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (K:ℕ):=TM2.Cfg (Alphabet K) (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (Alphabet K) (Phase K) Register
variable {K:ℕ}
def slot (i:Fin K):GuardedExpand.Bank→Bank K
  | .copy .source=>.word i | .count=>.unary i | k=>.temp k
def back :Bank K→GuardedExpand.Bank
  | .word _=>.copy .source | .unary _=>.count | .temp k=>k
theorem slot_inverse (i:Fin K):Function.LeftInverse back (slot i):=by
  intro a;cases a with
  | copy k=>cases k <;> rfl
  | _=>rfl
def layout (i:Fin K):Layout GuardedExpand.Alphabet (Alphabet K):=⟨⟨slot i,(slot_inverse i).injective⟩,fun _=>Equiv.refl Bool⟩
def phaseAt (K j:ℕ):Phase K:=if h:j<K then .field ⟨j,h⟩ (.copy (.read true)) else .done
def machine :Phase K→Stmt K
  | .field i q=>relocate (layout i) (Phase.field i) (fun _=>phaseAt K (i.val+1)) (GuardedExpand.machine q)
  | .done=>.halt

def owners (w:ℕ) (xs:Fin K→ℕ) (unary:Fin K→List Bool):Bank K→List Bool
  | .word i=>bits w (xs i) | .unary i=>unary i | .temp _=>[]
def cfg (p:Option (Phase K)) (w:ℕ) (xs:Fin K→ℕ) (unary:Fin K→List Bool):Cfg K:=⟨p,none,owners w xs unary⟩

theorem fieldRun (i:Fin K) (w h m N:ℕ) (xs:Fin K→ℕ) (unary:Fin K→List Bool) (hu:unary i=[])
    (hx:xs i<2^w) (hsmall:N≤m^(2*h)) (hcoord:xs i≤N):
    ∃ t≤GuardedExpand.guardedPrice w h m,Ticks (TM2.step machine) t
      (cfg (some (.field i (.copy (.read true)))) w xs unary)
      (cfg (some (phaseAt K (i.val+1))) w xs (Function.update unary i (List.replicate (xs i) true))):=by
  obtain ⟨n,hn,hr⟩:=GuardedExpand.encoded_small w h m N (xs i) hx hsmall hcoord
  obtain ⟨s,hs,hp,hf⟩:=halt_to_next (layout i) (Phase.field i) (fun _=>phaseAt K (i.val+1))
    GuardedExpand.machine machine (fun _=>rfl) hr
    (b:=cfg (some (.field i (.copy (.read true)))) w xs unary) (by
      refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k with
      | copy k=>cases k <;> rfl
      | count=>exact hu
      | work=>rfl)
  have he:s=owners w xs (Function.update unary i (List.replicate (xs i) true)):=by
    funext j
    cases j with
    | word j=>
      by_cases hj:j=i
      · subst j
        have hh:=congrFun hp (GuardedExpand.Bank.copy .source)
        change List.map id (s (.word i))=bits w (xs i) at hh
        rw [List.map_id] at hh;exact hh
      · exact hf _ (fun k hk=>by cases k with
        | copy k=>cases k <;> first | exact hj (Bank.word.inj hk) | cases hk
        | _=>cases hk)
    | unary j=>
      by_cases hj:j=i
      · subst j
        have hh:=congrFun hp GuardedExpand.Bank.count
        change List.map id (s (.unary i))=List.replicate (xs i) true at hh
        rw [List.map_id] at hh
        simpa [owners,Function.update_self] using hh
      · have hh:=hf (.unary j) (fun k hk=>by cases k with
          | copy k=>cases k <;> cases hk
          | count=>exact hj (Bank.unary.inj hk)
          | work=>cases hk)
        simpa [cfg,owners,Function.update_of_ne hj] using hh
    | temp k=>
      cases k with
      | count=>exact hf _ (fun j hj=>by cases j with | copy j=>cases j <;> cases hj | _=>cases hj)
      | work=>
        have hh:=congrFun hp GuardedExpand.Bank.work
        change List.map id (s (.temp .work))=[] at hh
        rw [List.map_id] at hh;exact hh
      | copy j=>cases j with
        | source=>exact hf _ (fun j hj=>by cases j with | copy j=>cases j <;> cases hj | _=>cases hj)
        | saved=>
          have hh:=congrFun hp (GuardedExpand.Bank.copy .saved)
          change List.map id (s (.temp (.copy .saved)))=[] at hh
          rw [List.map_id] at hh;exact hh
        | reverseCopy=>
          have hh:=congrFun hp (GuardedExpand.Bank.copy .reverseCopy)
          change List.map id (s (.temp (.copy .reverseCopy)))=[] at hh
          rw [List.map_id] at hh;exact hh
        | forwardCopy=>
          have hh:=congrFun hp (GuardedExpand.Bank.copy .forwardCopy)
          change List.map id (s (.temp (.copy .forwardCopy)))=[] at hh
          rw [List.map_id] at hh;exact hh
  rw [he] at hs
  exact ⟨n,hn,hs⟩

def loaded (xs:Fin K→ℕ) (j:ℕ) (i:Fin K):List Bool:=if i.val<j then List.replicate (xs i) true else []
theorem loaded_step (xs:Fin K→ℕ) (j:ℕ) (hj:j<K):
    Function.update (loaded xs j) ⟨j,hj⟩ (List.replicate (xs ⟨j,hj⟩) true)=loaded xs (j+1):=by
  funext i
  by_cases he:i.val=j
  · have hi:i=⟨j,hj⟩:=Fin.ext he
    subst i
    simp [loaded]
  · have hi:i≠⟨j,hj⟩:=fun eq=>he (congrArg Fin.val eq)
    rw [Function.update_of_ne hi]
    have hh:i.val<j↔i.val<j+1:=by omega
    simp [loaded,hh]

theorem runFrom (w h m N:ℕ) (xs:Fin K→ℕ) (hx:∀ i,xs i<2^w) (hsmall:N≤m^(2*h)) (hcoord:∀i,xs i≤N)
    (j n:ℕ) (hj:j+n=K):
    ∃ t≤n*GuardedExpand.guardedPrice w h m,Ticks (TM2.step machine) t
      (cfg (some (phaseAt K j)) w xs (loaded xs j))
      (cfg (some .done) w xs (fun i=>List.replicate (xs i) true)):=by
  induction n generalizing j with
  | zero=>
    have hj:j=K:=by omega
    subst j
    have hl:loaded xs K=fun i=>List.replicate (xs i) true:=by funext i;simp [loaded,i.isLt]
    refine ⟨0,by simp,?_⟩
    simp [phaseAt,hl]
    exact Ticks.nil _
  | succ n ih=>
    have hk:j<K:=by omega
    obtain ⟨a,ha,h1⟩:=fieldRun ⟨j,hk⟩ w h m N xs (loaded xs j) (by simp [loaded])
      (hx ⟨j,hk⟩) hsmall (hcoord ⟨j,hk⟩)
    rw [loaded_step xs j hk] at h1
    obtain ⟨b,hb,h2⟩:=ih (j+1) (by omega)
    refine ⟨a+b,?_,?_⟩
    · rw [Nat.succ_mul];omega
    · rw [phaseAt,dite_eq_left hk];exact ticks_join h1 h2
def input (w:ℕ) (xs:Fin K→ℕ):Cfg K:=cfg (some (phaseAt K 0)) w xs (fun _=>[])
def output (w:ℕ) (xs:Fin K→ℕ):Cfg K:=cfg none w xs (fun i=>List.replicate (xs i) true)

theorem encoded_expansions (w h m N:ℕ) (xs:Fin K→ℕ) (hx:∀ i,xs i<2^w)
    (hsmall:N≤m^(2*h)) (hcoord:∀i,xs i≤N):
    ∃ t≤K*GuardedExpand.guardedPrice w h m+1,Ticks (TM2.step machine) t (input w xs) (output w xs):=by
  obtain ⟨n,hn,hr⟩:=runFrom w h m N xs hx hsmall hcoord 0 K (by simp)
  have h0:loaded xs 0=fun _=>[]:=by funext i;simp [loaded]
  rw [h0] at hr
  have h1:Ticks (TM2.step machine) 1 (cfg (some .done) w xs (fun i=>List.replicate (xs i) true)) (output w xs):=ticks_one rfl
  exact ⟨n+1,by omega,ticks_join hr h1⟩

theorem stack_calls (p:Phase K):stackCalls (machine p)≤3:=by
  cases p with
  | field i q=>rw [machine,relocate_calls];exact GuardedExpand.stack_calls q
  | done=>simp [machine,stackCalls]

theorem input_bound (w:ℕ) (xs:Fin K→ℕ):Bounded (input w xs).stk w:=by
  intro k;cases k <;> simp [input,cfg,owners,bits_length]
private theorem stmt_support (q:Stmt K):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (K:ℕ):∃ S,TM1.Supports (tr (@machine K)) S:=by
  have H:TM2.Supports (@machine K) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ H⟩
def ordinaryClock (K w h m:ℕ):ℕ:=
  let n:=K*GuardedExpand.guardedPrice w h m+1
  n*(1+3*(2*(w+3*n)+3))
theorem encoded_expansions_one_tape (w h m N:ℕ) (xs:Fin K→ℕ) (hx:∀ i,xs i<2^w)
    (hsmall:N≤m^(2*h)) (hcoord:∀i,xs i≤N):
    ∃ z:TapeCfg (Alphabet K) (Phase K) Register,∃ t≤ordinaryClock K w h m,
      TrCfg (output w xs) z ∧ Ticks (TM1.step (tr machine)) t (packedTape w (input w xs)) z:=by
  obtain ⟨n,hn,hT⟩:=encoded_expansions w h m N xs hx hsmall hcoord
  have hb:=input_bound w xs
  obtain ⟨z,t,ht,hrel,hr⟩:=translate_run machine hT (packedTape_related _ _ hb) _ 3 hb stack_calls
  exact ⟨z,t,ht.trans (by unfold ordinaryClock;exact Nat.mul_le_mul hn (by omega)),hrel,hr⟩
end SharpSparseBases.Algorithm.Binary.ExpandFields
