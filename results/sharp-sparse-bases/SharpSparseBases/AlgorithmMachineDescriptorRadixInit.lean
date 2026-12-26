module
public import SharpSparseBases.AlgorithmMachineDescriptorCanonicalRanks
public import SharpSparseBases.AlgorithmMachineFiniteFanout
import Mathlib.Tactic

/-! Actual descriptor rank odometer initialization from four retained
unary dimension owners. Physical fanout copies each reused count to
a distinct high digit owner, followed by one charged pop per digit.
No preconstructed radix states. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorRadixInit
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
abbrev Bank (K:ℕ):=FiniteFanout.Bank (UnaryTupleLoop.Bank K) 4
abbrev Alphabet {K:ℕ}:Bank K→Type:=FiniteFanout.Alphabet
abbrev Register:=Option Bool
inductive Phase (K:ℕ) | copy (p:FiniteFanout.Phase K) | pop (i:Fin K) | done deriving DecidableEq
abbrev Cfg (K:ℕ):=TM2.Cfg (@Alphabet K) (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (@Alphabet K) (Phase K) Register
def slots {K:ℕ} (i:Fin K):UnaryTupleLoop.Bank K:=.od (.hi i)
theorem slots_inj {K:ℕ}:Function.Injective (@slots K):=by intro a b h; exact LocalOdometer.Bank.hi.inj (UnaryTupleLoop.Bank.od.inj h)
def next {K:ℕ} (i:Fin K):Phase K:=if h:i.val+1<K then .pop ⟨i.val+1,h⟩ else .done
def afterCopy (K:ℕ):Phase K:=if h:0<K then .pop ⟨0,h⟩ else .done
def layout (K:ℕ):Layout (@Alphabet K) (@Alphabet K):=⟨Function.Embedding.refl _,fun _=>Equiv.refl Bool⟩
def machine {K:ℕ} (route:Fin K→Fin 4):Phase K→Stmt K
  | .copy p=>relocate (layout K) Phase.copy (fun _=>afterCopy K) (FiniteFanout.machine slots slots_inj route p)
  | .pop i=>.pop (.child (slots i)) (fun _ _=>none) (.goto fun _=>next i)
  | .done=>.halt
def dim (R C N B:ℕ):Fin 4→ℕ:=![R,C,N,B]
def words (D:Fin 4→ℕ):Fin 4→List Bool:=fun i=>List.replicate (D i) false
def child {K:ℕ} (H:Fin K→List Bool) (out:List Bool):UnaryTupleLoop.Bank K→List Bool:=
  UnaryTupleLoop.owners (fun _=>[],H) out
def cfg {K:ℕ} (p:Option (Phase K)) (H:Fin K→List Bool) (D:Fin 4→ℕ) (out:List Bool):Cfg K:=
  ⟨p,none,FiniteFanout.owners (child H out) (words D)⟩
theorem copy_run {K:ℕ} (hK:0<K) (route:Fin K→Fin 4) (D:Fin 4→ℕ) (out:List Bool):
    Ticks (TM2.step (machine route)) (LocalRouteCopy.priceFrom route ⟨0,hK⟩ (words D)+1)
      (cfg (some (.copy (.run (LocalRouteCopy.firstPhase K)))) (fun _=>[]) D out)
      (cfg (some (afterCopy K)) (fun i=>words D (route i)) D out):=by
  obtain ⟨z,h,hl,hv,hc,hf,hs,hw⟩:=FiniteFanout.encoded_active slots slots_inj route (child (fun _=>[]) out) (words D) hK (fun _=>rfl)
  have hz:z=⟨some .done,none,z.stk⟩:=by cases z;simp_all
  have hhalt:TM2.step (FiniteFanout.machine slots slots_inj route) z=some ⟨none,none,z.stk⟩:=by rw [hz];rfl
  have hr:Related (layout K) Phase.copy (fun _=>afterCopy K)
      (FiniteFanout.cfg (some (.run (LocalRouteCopy.firstPhase K))) none (child (fun _=>[]) out) (words D))
      (cfg (some (.copy (.run (LocalRouteCopy.firstPhase K)))) (fun _=>[]) D out):=by
    refine ⟨rfl,rfl,?_⟩;funext q;change (FiniteFanout.owners _ _ q).map id=_;simp [FiniteFanout.cfg]
  obtain ⟨s,ht,hp,_⟩:=halt_to_next (layout K) Phase.copy (fun _=>afterCopy K)
    (FiniteFanout.machine slots slots_inj route) (machine route) (fun _=>rfl) (ticks_join h (ticks_one hhalt)) hr
  have e:s=FiniteFanout.owners (child (fun i=>words D (route i)) out) (words D):=by
    funext q
    have he:=congrFun hp q
    change (s q).map id=z.stk q at he
    rw [List.map_id] at he
    rw [he]
    cases q with
    | source i=>exact hs i
    | work=>exact hw
    | child b=>cases b with
      | od b=>cases b with
        | hi i=>exact hc i
        | lo i=>exact hf _ (by intro r; simp [slots])
      | work=>exact hf _ (by intro r; simp [slots])
      | out=>exact hf _ (by intro r; simp [slots])
  rw [e] at ht
  exact ht
theorem pop_step {K:ℕ} (route:Fin K→Fin 4) (i:Fin K) (H:Fin K→List Bool) (D:Fin 4→ℕ) (out:List Bool):
    TM2.step (machine route) (cfg (some (.pop i)) H D out)=some (cfg (some (next i)) (Function.update H i (H i).tail) D out):=by
  simp [machine,TM2.step,TM2.stepAux,cfg,FiniteFanout.owners,child,slots,UnaryTupleLoop.owners,LocalOdometer.owners]
  funext q
  cases q with
  | child b=>cases b with
    | od b=>cases b with
      | hi j=>by_cases hj:j=i <;> simp [Function.update,hj,FiniteFanout.owners,UnaryTupleLoop.owners,LocalOdometer.owners]
      | lo j=>rfl
    | _=>rfl
  | _=>rfl
theorem pop_run {K:ℕ} (route:Fin K→Fin 4) (i:Fin K) (H:Fin K→List Bool) (D:Fin 4→ℕ) (out:List Bool):
    Ticks (TM2.step (machine route)) (K-i.val) (cfg (some (.pop i)) H D out)
      (cfg (some .done) (fun j=>if i.val≤j.val then (H j).tail else H j) D out):=by
  have h:=ticks_one (pop_step route i H D out)
  let H':=Function.update H i (H i).tail
  by_cases hn:i.val+1<K
  · have h' := pop_run route ⟨i.val+1,hn⟩ H' D out
    have he:(fun j:Fin K=>if i.val+1≤j.val then (H' j).tail else H' j)=fun j=>if i.val≤j.val then (H j).tail else H j:=by
      funext j;by_cases hj:j=i
      · subst j;simp [H']
      · have hne:j.val≠i.val:=fun e=>hj (Fin.ext e)
        have hh:i.val+1≤j.val↔i.val≤j.val:=by omega
        simp [H',hj,hh]
    rw [he] at h'
    rw [show next i=.pop ⟨i.val+1,hn⟩ by simp [next,hn]] at h
    have ht:=ticks_join h h'
    have hlen:1+(K-(i.val+1))=K-i.val:=by omega
    change Ticks _ (1+(K-(i.val+1))) _ _ at ht
    rw [hlen] at ht;exact ht
  · have he:H'=(fun j:Fin K=>if i.val≤j.val then (H j).tail else H j):=by
      funext j;by_cases hj:j=i
      · subst j;simp [H']
      · have hne:j.val≠i.val:=fun e=>hj (Fin.ext e)
        have hlt:¬i.val≤j.val:=by have:=j.isLt;omega
        simp [H',hj,hlt]
    have hlen:K-i.val=1:=by have:=i.isLt;omega
    rw [hlen]
    change Ticks _ 1 _ (cfg (some (next i)) H' D out) at h
    rw [he,show next i=.done by simp [next,hn]] at h
    exact h
termination_by K-i.val
decreasing_by omega
theorem encoded {K:ℕ} (hK:0<K) (route:Fin K→Fin 4) (D:Fin 4→ℕ) (out:List Bool):
    Ticks (TM2.step (machine route)) (LocalRouteCopy.priceFrom route ⟨0,hK⟩ (words D)+1+K+1)
      (cfg (some (.copy (.run (LocalRouteCopy.firstPhase K)))) (fun _=>[]) D out)
      (cfg none (fun i=>List.replicate (D (route i)-1) false) D out):=by
  have h:=copy_run hK route D out
  have h' := pop_run route ⟨0,hK⟩ (fun i=>words D (route i)) D out
  simp only [Nat.zero_le,ite_true,Nat.sub_zero] at h'
  have H:(fun i:Fin K=>(words D (route i)).tail)=fun i=>List.replicate (D (route i)-1) false:=by
    funext i;simp [words,List.tail_replicate]
  rw [H] at h'
  rw [show afterCopy K=.pop ⟨0,hK⟩ by simp [afterCopy,hK]] at h
  have hf:TM2.step (machine route) (cfg (some .done) (fun i=>List.replicate (D (route i)-1) false) D out)=
    some (cfg none (fun i=>List.replicate (D (route i)-1) false) D out):=rfl
  exact ticks_join (ticks_join h h') (ticks_one hf)
end SharpSparseBases.Algorithm.Binary.DescriptorRadixInit
