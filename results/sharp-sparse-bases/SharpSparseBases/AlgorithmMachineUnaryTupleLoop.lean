module
public import SharpSparseBases.AlgorithmMachineUnaryTupleEmit
public import SharpSparseBases.AlgorithmMachineLocalRankBijection
import Mathlib.Tactic

/-! Repeated physical tuple emission and actual mixed-radix carry,
using the same live unary rank owners. The stream is constructed in
reverse order then available for one paid reversal. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.UnaryTupleLoop
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
open LocalOdometer (State iterate initialState overflow capacity Canonical)
inductive Bank (K:ℕ) | od (b:LocalOdometer.Bank K) | work | out deriving DecidableEq,Repr,Fintype
inductive Phase (K:ℕ) | emit (p:UnaryTupleEmit.Phase K) | advance (p:LocalOdometer.Phase K) | after (b:Bool) | done
deriving DecidableEq,Repr,Fintype
abbrev Alphabet {K:ℕ} (_:Bank K):=Bool
abbrev Register:=Option Bool
abbrev Cfg (K:ℕ):=TM2.Cfg (@Alphabet K) (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (@Alphabet K) (Phase K) Register
def emitSlot {K:ℕ}:UnaryTupleEmit.Bank K→Bank K
  | .rank i=>.od (.lo i) | .work=>.work | .out=>.out
def emitLayout (K:ℕ):Layout (@UnaryTupleEmit.Alphabet K) (@Alphabet K):=
  ⟨⟨emitSlot,by intro a b h;cases a <;> cases b <;> simp_all [emitSlot]⟩,fun _=>Equiv.refl Bool⟩
def odLayout (K:ℕ):Layout (@LocalOdometer.Alphabet K) (@Alphabet K):=
  ⟨⟨Bank.od,fun _ _ h=>Bank.od.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine {K:ℕ}:Phase K→Stmt K
  | .emit p=>relocate (emitLayout K) Phase.emit (fun _=>.advance (LocalOdometer.firstPhase K)) (UnaryTupleEmit.machine p)
  | .advance p=>relocate (odLayout K) Phase.advance (fun r=>.after (r.getD true)) (LocalOdometer.machine p)
  | .after b=>.load (fun _=>none) (.goto fun _=>if b then .done else .emit (UnaryTupleEmit.start K))
  | .done=>.halt
def owners {K:ℕ} (s:State K) (out:List Bool):Bank K→List Bool
  | .od b=>LocalOdometer.owners s.1 s.2 b | .out=>out | .work=>[]
def cfg {K:ℕ} (p:Option (Phase K)) (r:Register) (s:State K) (out:List Bool):Cfg K:=⟨p,r,owners s out⟩
def input {K:ℕ} (rad:Fin K→ℕ) (out:List Bool):Cfg K:=
  cfg (some (.emit (UnaryTupleEmit.start K))) none (initialState rad) out
theorem stack_calls {K:ℕ} (p:Phase K):stackCalls (machine p)≤3:=by
  cases p with
  | emit p=>rw [machine,relocate_calls];exact UnaryTupleEmit.stack_calls p
  | advance p=>rw [machine,relocate_calls];exact (LocalOdometer.stack_calls p).trans (by decide)
  | _=>simp [machine,stackCalls]

theorem emit_stage {K:ℕ} (hK:0<K) (s:State K) (out:List Bool) (U:ℕ)
    (hU:∀ j,(s.1 j).length≤U):
    ∃ n≤K*(2*U+5)+1,Ticks (TM2.step machine) n
      (cfg (some (.emit (UnaryTupleEmit.start K))) none s out)
      (cfg (some (.advance (LocalOdometer.firstPhase K))) none s (UnaryTupleEmit.payload s.1++out)) :=by
  obtain ⟨n,hn,h⟩:=UnaryTupleEmit.encoded s.1 out U hK hU
  have hr:Related (emitLayout K) Phase.emit (fun _=>.advance (LocalOdometer.firstPhase K))
      (UnaryTupleEmit.cfg (some (UnaryTupleEmit.start K)) none s.1 out)
      (cfg (some (.emit (UnaryTupleEmit.start K))) none s out):=by
    refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,emitLayout,emitSlot,cfg,owners,UnaryTupleEmit.cfg,UnaryTupleEmit.owners,LocalOdometer.owners]
  obtain ⟨t,ht,hp,hf⟩:=halt_to_next (emitLayout K) Phase.emit (fun _=>.advance (LocalOdometer.firstPhase K))
    UnaryTupleEmit.machine machine (fun _=>rfl) h hr
  have he:t=owners s (UnaryTupleEmit.payload s.1++out):=by
    funext k
    have hv (j:UnaryTupleEmit.Bank K):t (emitSlot j)=UnaryTupleEmit.owners s.1 (UnaryTupleEmit.payload s.1++out) j:=by
      have h:=congrFun hp j;change (t (emitSlot j)).map id=_ at h;simpa using h
    cases k with
    | out=>exact hv .out
    | work=>exact hv .work
    | od b=>cases b with
      | lo j=>exact hv (.rank j)
      | hi j=>exact hf _ (by intro a;cases a <;> simp [emitLayout,emitSlot])
  exact ⟨n,hn,by rw [he] at ht;exact ht⟩

theorem advance_stage {K:ℕ} (rad:Fin K→ℕ) (hr:∀i,0<rad i) (U n:ℕ)
    (hU:∀i,rad i≤U) (out:List Bool):
    let s:=iterate (initialState rad) n
    let z:=iterate (initialState rad) (n+1)
    ∃ t≤K*(U+2)+1,Ticks (TM2.step machine) t
      (cfg (some (.advance (LocalOdometer.firstPhase K))) none s out)
      (cfg (some (.after (overflow s))) (some (overflow s)) z out) :=by
  intro s z
  obtain ⟨t,ht,h⟩:=LocalOdometer.actual_iterate_step rad hr U n hU none
  have hre:Related (odLayout K) Phase.advance (fun r=>.after (r.getD true))
      (LocalOdometer.cfg (LocalOdometer.firstPhase K) none s.1 s.2)
      (cfg (some (.advance (LocalOdometer.firstPhase K))) none s out):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (owners s out (.od k)).map id=LocalOdometer.owners s.1 s.2 k
    cases k <;> simp [owners,LocalOdometer.owners]
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (odLayout K) Phase.advance (fun r=>.after (r.getD true))
    LocalOdometer.machine machine (fun _=>rfl) h hre
  have he:u=owners z out:=by
    funext k
    cases k with
    | od b=>have h:=congrFun hp b;change (u (.od b)).map id=LocalOdometer.owners z.1 z.2 b at h;simpa [owners] using h
    | work=>exact hf _ (by intro a;cases a <;> simp [odLayout])
    | out=>exact hf _ (by intro a;cases a <;> simp [odLayout])
  exact ⟨t,ht,by rw [he] at hu;exact hu⟩
def stepBound (K U:ℕ):ℕ:=K*(2*U+5)+1+K*(U+2)+1+1
theorem stage {K:ℕ} (hK:0<K) (rad:Fin K→ℕ) (hr:∀i,0<rad i) (U n:ℕ)
    (hU:∀i,rad i≤U) (out:List Bool):
    let s:=iterate (initialState rad) n
    let z:=iterate (initialState rad) (n+1)
    ∃ t≤stepBound K U,Ticks (TM2.step machine) t
      (cfg (some (.emit (UnaryTupleEmit.start K))) none s out)
      (cfg (some (if overflow s then .done else .emit (UnaryTupleEmit.start K))) none z
        (UnaryTupleEmit.payload s.1++out)) :=by
  intro s z
  have hL:∀j,(s.1 j).length≤U:=by
    intro j
    have h:=LocalOdometer.iterate_radix (initialState rad) n j
    rw [LocalOdometer.initial_radix rad hr] at h
    change (s.1 j).length+(s.2 j).length+1=rad j at h
    have hh:=hU j
    omega
  obtain ⟨t,ht,h₁⟩:=emit_stage hK s out U hL
  obtain ⟨u,hu,h₂⟩:=advance_stage rad hr U n hU (UnaryTupleEmit.payload s.1++out)
  have h₃:TM2.step machine (cfg (some (.after (overflow s))) (some (overflow s)) z (UnaryTupleEmit.payload s.1++out))=
      some (cfg (some (if overflow s then .done else .emit (UnaryTupleEmit.start K))) none z (UnaryTupleEmit.payload s.1++out)):=rfl
  exact ⟨t+u+1,by unfold stepBound;omega,ticks_join (ticks_join h₁ h₂) (ticks_one h₃)⟩

def emitN (f:ℕ→List Bool) (n:ℕ) : ℕ→List Bool→List Bool
  | 0,out=>out
  | k+1,out=>emitN f (n+1) k (f n++out)

theorem until_end {K:ℕ} (hK:0<K) (rad:Fin K→ℕ) (hr:∀i,0<rad i) (U n:ℕ)
    (hU:∀i,rad i≤U) (out:List Bool) (hn:n<capacity (initialState rad)):
    let Cn:=capacity (initialState rad)
    let f:=fun m=>UnaryTupleEmit.payload (iterate (initialState rad) m).1
    ∃ t≤(Cn-n)*stepBound K U,Ticks (TM2.step machine) t
      (cfg (some (.emit (UnaryTupleEmit.start K))) none (iterate (initialState rad) n) out)
      (cfg (some .done) none (iterate (initialState rad) Cn) (emitN f n (Cn-n) out)) :=by
  intro Cn f
  obtain ⟨t,ht,h⟩:=stage hK rad hr U n hU out
  have ho:=LocalOdometer.iterate_overflow rad n hn
  by_cases he:n+1=Cn
  · have hcap:Cn-n=1:=by omega
    refine ⟨t,?_,?_⟩
    · rwa [hcap,Nat.one_mul]
    · rw [hcap,emitN,emitN]
      simp [ho,show n+1=capacity (initialState rad) from he] at h
      exact h
  · have hn':n+1<capacity (initialState rad):=by change n+1<Cn;omega
    simp [ho,show n+1≠capacity (initialState rad) from he] at h
    obtain ⟨u,hu,hu'⟩:=until_end hK rad hr U (n+1) hU (f n++out) hn'
    refine ⟨t+u,?_,?_⟩
    · have hcap:Cn-n=(Cn-(n+1))+1:=by omega
      rw [hcap,Nat.add_mul,Nat.one_mul]
      dsimp [Cn]
      omega
    · have hcap:Cn-n=(Cn-(n+1))+1:=by omega
      rw [hcap,emitN]
      exact ticks_join h hu'
termination_by capacity (initialState rad)-n
decreasing_by omega

theorem encoded {K:ℕ} (hK:0<K) (rad:Fin K→ℕ) (hr:∀i,0<rad i) (U:ℕ)
    (hU:∀i,rad i≤U) (out:List Bool):
    let Cn:=capacity (initialState rad)
    let f:=fun m=>UnaryTupleEmit.payload (iterate (initialState rad) m).1
    ∃ t≤Cn*stepBound K U+1,Ticks (TM2.step machine) t (input rad out)
      (cfg none none (iterate (initialState rad) Cn) (emitN f 0 Cn out)) :=by
  intro Cn f
  have hpos:0<capacity (initialState rad):=(LocalOdometer.initial_rank rad) ▸ LocalOdometer.rank_lt_capacity (initialState rad)
  obtain ⟨t,ht,h⟩:=until_end hK rad hr U 0 hU out hpos
  have hhalt:TM2.step machine (cfg (some .done) none (iterate (initialState rad) Cn) (emitN f 0 Cn out))=
      some (cfg none none (iterate (initialState rad) Cn) (emitN f 0 Cn out)):=rfl
  refine ⟨t+1,?_,?_⟩
  · simpa only [Nat.sub_zero] using Nat.add_le_add_right ht 1
  · simp only [Nat.sub_zero] at h
    exact ticks_join h (ticks_one hhalt)
end SharpSparseBases.Algorithm.Binary.UnaryTupleLoop
