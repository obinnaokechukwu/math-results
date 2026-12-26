module
public import SharpSparseBases.AlgorithmMachineLocalEnumeration
public import SharpSparseBases.AlgorithmMachineCountedStackCompiler
import Mathlib.Tactic
/-! Actual unary product of positive alphabet sizes by counted odometer
traversal. The loop pushes a token per rank, advances the actual mixed
radix state and halts on the physical overflow flag. No given capacity
or product word. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CapacityUnary
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open LocalOdometer (Banks State initialState iterate overflow capacity)
inductive Bank (K:ℕ) | axis (b:LocalOdometer.Bank K) | count
deriving DecidableEq, Repr, Fintype
inductive Phase (K:ℕ) | push | advance (p:LocalOdometer.Phase K) | after | done
deriving DecidableEq, Repr
instance {K:ℕ}:Inhabited (Phase K):=⟨.done⟩
abbrev Alphabet {K:ℕ} (_:Bank K):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (K:ℕ):=TM2.Cfg (@Alphabet K) (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (@Alphabet K) (Phase K) Register
def odoLayout (K:ℕ):Layout (@LocalOdometer.Alphabet K) (@Alphabet K):=
  ⟨⟨Bank.axis,fun _ _ h=>Bank.axis.inj h⟩,fun _=>Equiv.refl Bool⟩
def go {K:ℕ} (p:Phase K):Stmt K:=.goto fun _=>p
def machine {K:ℕ}:Phase K→Stmt K
  | .push=>.push .count (fun _=>true) (go (.advance (LocalOdometer.firstPhase K)))
  | .advance p=>relocate (odoLayout K) Phase.advance (fun _=>.after) (LocalOdometer.machine p)
  | .after=>.branch (fun b=>b.getD false) (go .done) (go .push)
  | .done=>.halt
def owners {K:ℕ} (s:State K) (count:List Bool):Bank K→List Bool
  | .axis b=>LocalOdometer.owners s.1 s.2 b | .count=>count
def cfg {K:ℕ} (p:Option (Phase K)) (r:Register) (s:State K) (count:List Bool):Cfg K:=
  ⟨p,r,owners s count⟩
theorem stack_calls {K:ℕ} (p:Phase K):stackCalls (machine p)≤3:=by
  cases p with
  | push=>simp [machine,go,stackCalls]
  | advance p=>rw [machine,relocate_calls];exact (LocalOdometer.stack_calls p).trans (by decide)
  | after=>simp [machine,go,stackCalls]
  | done=>simp [machine,stackCalls]
theorem liftExact {J P:Type} [DecidableEq J]
    {h:ℕ}
    (e:Layout (fun _:J=>Bool) (@Alphabet h)) (tag:P→Phase h) (finish:Register→Phase h)
    (child:P→TM2.Stmt (fun _:J=>Bool) P Register)
    (code:∀p,machine (tag p)=relocate e tag finish (child p))
    {n} {start:TM2.Cfg (fun _:J=>Bool) P Register} {v:Register} {s:J→List Bool}
    (ht:Ticks (TM2.step child) n start ⟨none,v,s⟩)
    {a b:Bank h→List Bool} {q:P}
    (ha:Related e tag finish start ⟨some (tag q),start.var,a⟩)
    (hb:project e b=s) (hf:∀j,(∀k,j≠e.slot k)→b j=a j) :
    Ticks (TM2.step (@machine h)) n ⟨some (tag q),start.var,a⟩ ⟨some (finish v),v,b⟩ := by
  obtain ⟨t,ht,he,hframe⟩:=halt_to_next e tag finish child machine code ht ha
  have H:t=b:=by
    funext j
    by_cases hj:∃k,j=e.slot k
    · obtain ⟨k,rfl⟩:=hj
      have e1:=congrFun he k
      have e2:=congrFun hb k
      have hmap:(t (e.slot k)).map (e.symbols k).symm=(b (e.slot k)).map (e.symbols k).symm:=e1.trans e2.symm
      have H:=congrArg (List.map (e.symbols k)) hmap
      simpa [List.map_map,Function.comp_def] using H
    · have hw:∀k,j≠e.slot k:=fun k hk=>hj ⟨k,hk⟩
      exact (hframe j hw).trans (hf j hw).symm
  rw [H] at ht
  exact ht

theorem advanceRun {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (U n:ℕ) (hU:∀i,r i≤U)
    (count:List Bool) (v:Register):
    ∃t≤K*(U+2)+1,Ticks (TM2.step machine) t
      (cfg (some (.advance (LocalOdometer.firstPhase K))) v (iterate (initialState r) n) count)
      (cfg (some .after) (some (overflow (iterate (initialState r) n))) (iterate (initialState r) (n+1)) count) := by
  obtain ⟨t,ht,h⟩:=LocalOdometer.actual_iterate_step r hr U n hU v
  refine ⟨t,ht,?_⟩
  apply liftExact (odoLayout K) Phase.advance (fun _=>.after) LocalOdometer.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj
    cases j with
    | axis b=>exact (hj b rfl).elim
    | _=>rfl

theorem afterStep {K:ℕ} (b:Bool) (s:State K) (count:List Bool):
    TM2.step machine (cfg (some .after) (some b) s count)=
      some (cfg (some (if b then .done else .push)) (some b) s count):=by
  cases b <;> rfl


set_option linter.unusedSimpArgs false in
theorem pushStep {K:ℕ} (s:State K) (count:List Bool) (v:Register):
    TM2.step machine (cfg (some .push) v s count)=
      some (cfg (some (.advance (LocalOdometer.firstPhase K))) v s (true::count)) := by
  cases v with
  | none=>simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update];funext k;cases k <;> rfl
  | some b=>simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update];funext k;cases k <;> rfl


def stageClock (K U:ℕ):ℕ:=K*(U+2)+3

theorem oneStage {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (U n:ℕ) (hU:∀i,r i≤U)
    (count:List Bool) (v:Register):
    ∃t≤stageClock K U,Ticks (TM2.step machine) t
      (cfg (some .push) v (iterate (initialState r) n) count)
      (cfg (some (if overflow (iterate (initialState r) n) then .done else .push))
        (some (overflow (iterate (initialState r) n))) (iterate (initialState r) (n+1)) (true::count)):=by
  have h1:=ticks_one (pushStep (iterate (initialState r) n) count v)
  obtain ⟨t,ht,h2⟩:=advanceRun r hr U n hU (true::count) v
  have h3:=ticks_one (afterStep (overflow (iterate (initialState r) n)) (iterate (initialState r) (n+1)) (true::count))
  refine ⟨1+t+1,?_,ticks_join (ticks_join h1 h2) h3⟩
  unfold stageClock
  omega

theorem encoded_until_end {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (U n:ℕ)
    (hU:∀i,r i≤U) (hn:n<capacity (initialState r)) (v:Register) (count:List Bool):
    let C:=capacity (initialState r)
    ∃t≤(C-n)*stageClock K U,Ticks (TM2.step machine) t
      (cfg (some .push) v (iterate (initialState r) n) count)
      (cfg (some .done) (some true) (iterate (initialState r) C) (List.replicate (C-n) true++count)):=by
  intro C
  obtain ⟨t,ht,hs⟩:=oneStage r hr U n hU count v
  have ho:=LocalOdometer.iterate_overflow r n hn
  by_cases he:n+1=C
  · have hcap:C-n=1:=by omega
    simp [ho,show n+1=capacity (initialState r) from he] at hs
    refine ⟨t,?_,?_⟩
    · rw [hcap,one_mul];exact ht
    · rw [hcap]
      simpa [he,C] using hs
  · have hn':n+1<capacity (initialState r):=by change n+1<C;omega
    simp [ho,show n+1≠capacity (initialState r) from he] at hs
    obtain ⟨m,hm,hrun⟩:=encoded_until_end r hr U (n+1) hU hn' (some false) (true::count)
    have hcap:C-n=(C-(n+1))+1:=by omega
    refine ⟨t+m,?_,?_⟩
    · rw [hcap,Nat.add_mul,one_mul]
      dsimp [C];omega
    · rw [hcap,List.replicate_succ',List.append_assoc]
      exact ticks_join hs hrun
termination_by capacity (initialState r)-n
decreasing_by omega

theorem encoded_capacity {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (U:ℕ) (hU:∀i,r i≤U):
    let C:=capacity (initialState r)
    ∃n≤C*stageClock K U+1,Ticks (TM2.step machine) n
      (cfg (some .push) none (initialState r) [])
      (cfg none (some true) (iterate (initialState r) C) (List.replicate C true)):=by
  intro C
  have hC:0<C:=by
    have h:=LocalOdometer.rank_lt_capacity (initialState r)
    rw [LocalOdometer.initial_rank] at h
    exact h
  obtain ⟨n,hn,h1⟩:=encoded_until_end r hr U 0 hU hC none []
  simp only [Nat.sub_zero,List.append_nil] at hn h1
  change n≤C*stageClock K U at hn
  have h2:TM2.step machine (cfg (some .done) (some true) (iterate (initialState r) C) (List.replicate C true))=
      some (cfg none (some true) (iterate (initialState r) C) (List.replicate C true)):=rfl
  exact ⟨n+1,by omega,ticks_join h1 (ticks_one h2)⟩


theorem capacityFrom_product {K:ℕ} (r:Fin K→ℕ) (s:State K)
    (hrad:∀j,LocalOdometer.radix s.1 s.2 j=r j) (i:Fin K):
    LocalOdometer.capacityFrom i s.1 s.2=((List.ofFn r).drop i.val).prod:=by
  rw [LocalOdometer.capacityFrom,hrad]
  have hi:i.val<(List.ofFn r).length:=by simp
  rw [List.drop_eq_getElem_cons hi,List.getElem_ofFn,List.prod_cons]
  by_cases h:i.val+1<K
  · rw [dite_eq_left h,capacityFrom_product r s hrad ⟨i.val+1,h⟩]
  · rw [dite_eq_right h]
    have he:(List.ofFn r).drop (i.val+1)=[]:=by apply List.drop_eq_nil_iff.mpr;simp;omega
    rw [he,List.prod_nil]
termination_by K-i.val
decreasing_by omega

theorem capacity_product {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i):
    capacity (initialState r)=(List.ofFn r).prod:=by
  by_cases h:0<K
  · rw [capacity,dite_eq_left h,capacityFrom_product r _ (LocalOdometer.initial_radix r hr)]
    simp
  · have H:K=0:=by omega
    subst K
    simp [capacity]

end SharpSparseBases.Algorithm.Binary.CapacityUnary
