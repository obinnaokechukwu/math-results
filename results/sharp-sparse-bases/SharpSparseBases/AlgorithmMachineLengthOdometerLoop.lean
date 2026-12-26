module
public import SharpSparseBases.AlgorithmMachineLengthTupleEncode
public import SharpSparseBases.AlgorithmMachineLocalEnumeration
public import SharpSparseBases.AlgorithmMachineLocalRankBijection
public import SharpSparseBases.AlgorithmSampleTrials
import Mathlib.Tactic
/-! Actual positive length tuple loop. The high (unused) physical digit
banks determine descending source lengths, each plus one. Prepending the
whole encoded tuple produces the forward order after the odometer
finishes. Every visit and every rank update is physically charged. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LengthOdometerLoop
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
open LocalOdometer (State initialState iterate capacity overflow)
inductive Bank (K:ℕ) | odo (b:LocalOdometer.Bank K) | emit (b:LengthTupleEncode.Bank K)
deriving DecidableEq, Repr, Fintype
inductive Phase (K:ℕ) | emit (p:LengthTupleEncode.Phase K) | advance (p:LocalOdometer.Phase K) | again | done
deriving DecidableEq, Repr
instance {K:ℕ}:Inhabited (Phase K):=⟨.done⟩
abbrev Alphabet {K:ℕ} (_:Bank K):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (K:ℕ):=TM2.Cfg (@Alphabet K) (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (@Alphabet K) (Phase K) Register
def emitSlot {K:ℕ}:LengthTupleEncode.Bank K→Bank K
  | .rank i=>.odo (.hi i) | b=>.emit b
def emitLayout (K:ℕ):Layout (@LengthTupleEncode.Alphabet K) (@Alphabet K):=
  ⟨⟨emitSlot,by intro a b h;cases a <;> cases b <;> simp_all [emitSlot]⟩,fun _=>Equiv.refl Bool⟩
def odoLayout (K:ℕ):Layout (@LocalOdometer.Alphabet K) (@Alphabet K):=
  ⟨⟨Bank.odo,fun _ _ h=>Bank.odo.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine {K:ℕ}:Phase K→Stmt K
  | .emit p=>relocate (emitLayout K) Phase.emit (fun _=>.advance (LocalOdometer.firstPhase K)) (LengthTupleEncode.machine p)
  | .advance p=>relocate (odoLayout K) Phase.advance (fun _=>.again) (LocalOdometer.machine p)
  | .again=>.branch (fun r=>r.getD false) (.goto fun _=>.done)
      (.load (fun _=>none) (.goto fun _=>.emit (LengthTupleEncode.start K)))
  | .done=>.halt
def owners {K:ℕ} (s:State K) (out:List Bool):Bank K→List Bool
  | .odo b=>LocalOdometer.owners s.1 s.2 b
  | .emit .out=>out | .emit _=>[]
def cfg {K:ℕ} (q:Option (Phase K)) (v:Register) (s:State K) (out:List Bool):Cfg K:=
  ⟨q,v,owners s out⟩
def record {K:ℕ} (s:State K):List Bool:=true::(LengthTupleEncode.fields s.2).reverse.flatten
theorem stack_calls {K:ℕ} (q:Phase K):stackCalls (machine q)≤3:=by
  cases q with
  | emit p=>rw [machine,relocate_calls];exact LengthTupleEncode.stack_calls p
  | advance p=>rw [machine,relocate_calls];exact (LocalOdometer.stack_calls p).trans (by decide)
  | _=>simp [machine,stackCalls]

theorem emitRun {K:ℕ} (s:State K) (out:List Bool) (U:ℕ) (hU:∀j,(s.2 j).length≤U):
    ∃n≤K*(6*U+14)+2,Ticks (TM2.step machine) n
      (cfg (some (.emit (LengthTupleEncode.start K))) none s out)
      (cfg (some (.advance (LocalOdometer.firstPhase K))) none s (record s++out)):=by
  obtain ⟨n,hn,h⟩:=LengthTupleEncode.encoded_tuple s.2 out U hU
  have ha:Related (emitLayout K) Phase.emit (fun _=>.advance (LocalOdometer.firstPhase K))
    (LengthTupleEncode.cfg (some (LengthTupleEncode.start K)) none s.2 [] out)
    (cfg (some (.emit (LengthTupleEncode.start K))) none s out):=by
    refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  obtain ⟨v,hr,hp,hf⟩:=halt_to_next (emitLayout K) Phase.emit (fun _=>.advance (LocalOdometer.firstPhase K))
    LengthTupleEncode.machine machine (fun _=>rfl) h ha
  have he:v=owners s (record s++out):=by
    funext k
    by_cases hk:∃b,k=(emitLayout K).slot b
    · obtain ⟨b,rfl⟩:=hk
      have H:=congrFun hp b
      change List.map id _=_ at H
      rw [List.map_id] at H
      cases b <;> exact H
    · have hh:∀b,k≠(emitLayout K).slot b:=fun b hb=>hk ⟨b,hb⟩
      rw [hf k hh]
      cases k with
      | odo b=>rfl
      | emit b=>cases b with
        | out=>exact (hk ⟨.out,rfl⟩).elim
        | _=>rfl
  rw [he] at hr
  exact ⟨n,hn,hr⟩

theorem advanceRun {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (U j:ℕ) (hU:∀i,r i≤U) (out:List Bool):
    let s:=iterate (initialState r) j
    let t:=iterate (initialState r) (j+1)
    ∃n≤K*(U+2)+1,Ticks (TM2.step machine) n
      (cfg (some (.advance (LocalOdometer.firstPhase K))) none s out)
      (cfg (some .again) (some (overflow s)) t out):=by
  intro s t
  obtain ⟨n,hn,h⟩:=LocalOdometer.actual_iterate_step r hr U j hU none
  have ha:Related (odoLayout K) Phase.advance (fun _=>.again)
    (LocalOdometer.cfg (LocalOdometer.firstPhase K) none s.1 s.2)
    (cfg (some (.advance (LocalOdometer.firstPhase K))) none s out):=by
    refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];rfl
  obtain ⟨v,ht,hp,hf⟩:=halt_to_next (odoLayout K) Phase.advance (fun _=>.again) LocalOdometer.machine machine (fun _=>rfl) h ha
  have he:v=owners t out:=by
    funext k;cases k with
    | odo b=>
      have H:=congrFun hp b
      change List.map id _=_ at H
      rw [List.map_id] at H
      exact H
    | emit b=>rw [hf _ (by intro j h;change Bank.emit b=Bank.odo j at h;cases h)];cases b <;> rfl
  rw [he] at ht
  exact ⟨n,hn,ht⟩

def outputFrom {K:ℕ} (r:Fin K→ℕ) (j:ℕ):ℕ→List Bool→List Bool
  | 0,out=>out
  | n+1,out=>outputFrom r (j+1) n (record (iterate (initialState r) j)++out)
termination_by n _=>n
def stageClock (K U:ℕ):ℕ:=K*(6*U+14)+2+K*(U+2)+1+1

theorem oneStage {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (U j:ℕ) (hU:∀i,r i≤U) (out:List Bool):
    let s:=iterate (initialState r) j
    let t:=iterate (initialState r) (j+1)
    ∃n≤stageClock K U,Ticks (TM2.step machine) n
      (cfg (some (.emit (LengthTupleEncode.start K))) none s out)
      (cfg (some (if overflow s then .done else .emit (LengthTupleEncode.start K)))
        (if overflow s then some true else none) t (record s++out)):=by
  intro s t
  have hs:∀i,(s.2 i).length≤U:=by
    intro i
    have h:=LocalOdometer.iterate_radix (initialState r) j i
    rw [LocalOdometer.initial_radix r hr] at h
    unfold LocalOdometer.radix at h
    have H:=hU i
    change (s.1 i).length+(s.2 i).length+1=r i at h
    omega
  obtain ⟨n,hn,h1⟩:=emitRun s out U hs
  obtain ⟨m,hm,h2⟩:=advanceRun r hr U j hU (record s++out)
  have h3:TM2.step machine (cfg (some .again) (some (overflow s)) t (record s++out))=
      some (cfg (some (if overflow s then .done else .emit (LengthTupleEncode.start K)))
        (if overflow s then some true else none) t (record s++out)):=by
    cases h:overflow s <;> rfl
  exact ⟨n+m+1,by unfold stageClock;omega,ticks_join (ticks_join h1 h2) (ticks_one h3)⟩

theorem runToEnd {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (U j:ℕ) (hU:∀i,r i≤U)
    (hj:j<capacity (initialState r)) (out:List Bool):
    let C:=capacity (initialState r)
    ∃n≤(C-j)*stageClock K U,Ticks (TM2.step machine) n
      (cfg (some (.emit (LengthTupleEncode.start K))) none (iterate (initialState r) j) out)
      (cfg (some .done) (some true) (iterate (initialState r) C) (outputFrom r j (C-j) out)):=by
  intro C
  obtain ⟨n,hn,h⟩:=oneStage r hr U j hU out
  have hov:overflow (iterate (initialState r) j)=decide (j+1=C):=LocalOdometer.iterate_overflow r j hj
  by_cases hlast:j+1=C
  · have he:overflow (iterate (initialState r) j)=true:=by
      rw [hov];simp [hlast]
    rw [he] at h
    have hd:C-j=1:=by omega
    rw [hd,outputFrom,outputFrom];rw [hlast] at h
    exact ⟨n,by simpa using hn,by simpa using h⟩
  · have he:overflow (iterate (initialState r) j)=false:=by rw [hov];simp [hlast]
    rw [he] at h
    obtain ⟨m,hm,h2⟩:=runToEnd r hr U (j+1) hU (by omega) (record (iterate (initialState r) j)++out)
    change m≤(C-(j+1))*stageClock K U at hm
    have hd:C-j=C-(j+1)+1:=by omega
    rw [hd,outputFrom]
    refine ⟨n+m,?_,by simpa using ticks_join h h2⟩
    rw [Nat.add_mul,one_mul]
    omega
termination_by capacity (initialState r)-j
decreasing_by omega

theorem encoded_all {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (U:ℕ) (hU:∀i,r i≤U):
    let C:=capacity (initialState r)
    ∃n≤C*stageClock K U+1,Ticks (TM2.step machine) n
      (cfg (some (.emit (LengthTupleEncode.start K))) none (initialState r) [false])
      (cfg none (some true) (iterate (initialState r) C) (outputFrom r 0 C [false])):=by
  intro C
  have hC:0<C:=by
    have h:=LocalOdometer.rank_lt_capacity (initialState r)
    rw [LocalOdometer.initial_rank] at h
    exact h
  obtain ⟨n,hn,h⟩:=runToEnd r hr U 0 hU hC [false]
  simp only [Nat.sub_zero] at h hn
  change n≤C*stageClock K U at hn
  have hz:TM2.step machine (cfg (some .done) (some true) (iterate (initialState r) C) (outputFrom r 0 C [false]))=
    some (cfg none (some true) (iterate (initialState r) C) (outputFrom r 0 C [false])):=rfl
  exact ⟨n+1,by omega,ticks_join h (ticks_one hz)⟩
end SharpSparseBases.Algorithm.Binary.LengthOdometerLoop
