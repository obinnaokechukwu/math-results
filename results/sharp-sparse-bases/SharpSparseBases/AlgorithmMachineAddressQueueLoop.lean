module
public import SharpSparseBases.AlgorithmMachineAddressQueueLoad
public import SharpSparseBases.AlgorithmMachineAddressQueueDrain

/-! Reuse the actual physical term controller on serial raw term queue.
No address is in the input queue. Retained table and emitted stream are
framed through all stages; intermediate stacks are physically drained
before the next input is parsed. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AddressQueueLoop
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler StackLinker

abbrev Bank := Option AddressTerm.Bank
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
inductive Phase
  | load (p : AddressQueueLoad.Phase) | term (p : AddressTerm.Phase)
  | drain (p : AddressQueueDrain.Phase) | reset | done
deriving DecidableEq, Repr, Fintype
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg
def loadLayout : Layout AddressQueueLoad.Alphabet Alphabet :=
  ⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl Bool⟩
def drainLayout : Layout AddressQueueDrain.Alphabet Alphabet :=
  ⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl Bool⟩
def termLayout : Layout AddressTerm.Alphabet Alphabet :=
  ⟨⟨some,fun _ _ h=>Option.some.inj h⟩,fun _=>Equiv.refl Bool⟩
def loadFinish (r : Reg) : Phase := if r=some true then .reset else .done
def machine : Phase→Stmt
  | .load p=>relocate loadLayout Phase.load loadFinish (AddressQueueLoad.machine p)
  | .term p=>relocate termLayout Phase.term (fun _=>.drain (.clear 0)) (AddressTerm.machine p)
  | .drain p=>relocate drainLayout Phase.drain (fun _=>.load .next) (AddressQueueDrain.machine p)
  | .reset=>.load (fun _=>none) (.goto (fun _=>.term (.sub (.next true))))
  | .done=>.halt

def input (queue table out : List Bool) (r : Reg) : Cfg :=
  ⟨some (.load .next),r,AddressQueueLoad.owners queue [] [] [] table out⟩

def output (queue table out : List Bool) : Cfg :=
  ⟨none,some false,AddressQueueLoad.owners queue [] [] [] table out⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by
  cases p with
  | load p=>rw [machine,relocate_calls];exact (AddressQueueLoad.stack_calls p).trans (by decide)
  | term p=>rw [machine,relocate_calls];exact AddressTerm.stack_calls p
  | drain p=>rw [machine,relocate_calls];exact (AddressQueueDrain.stack_calls p).trans (by decide)
  | reset | done=>decide

private theorem load_project (s : Bank→List Bool) : project loadLayout s=s := by
  funext k;change (s k).map id=s k;simp
private theorem drain_project (s : Bank→List Bool) : project drainLayout s=s := by
  funext k;change (s k).map id=s k;simp

private theorem boundRun {a z : Cfg} {n N : ℕ}
    (h : Ticks (TM2.step machine) n a z) (hs : Bounded a.stk N) :
    Bounded z.stk (N+3*n) := by
  induction h generalizing N with
  | nil a=>simpa using hs
  | @cons n a d z hh ht ih=>
    rcases a with ⟨p,r,s⟩
    cases p with
    | none=>cases hh
    | some p=>
      have hh' := Option.some.inj hh
      have hB := statement_size (machine p) r N hs
      change TM2.stepAux (machine p) r s=d at hh'
      rw [hh'] at hB
      have hB' := bound_mono hB (by have hq:=stack_calls p;omega : N+stackCalls (machine p)≤N+3)
      have he := ih hB'
      simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using he

def termOutput (w : ℕ) (prev : CoeffTable) (q : Degree) (m : Monomial) : List Bool :=
  match CoeffLoop.makeSpec w prev q m with
  | some spec=>CoeffLoad.packet spec.pre.length w (bits w m.2)
  | none=>[]

def rawTerm (b w : ℕ) (q : Degree) (m : Monomial) : List Bool :=
  AddressQueueLoad.rawTerm (AddressSubtract.degreePairs b q m.1) w (bits w m.2)

def termPrice (b w : ℕ) (q : Degree) (prev : CoeffTable) : ℕ :=
  (4*b+2)*q.length+3+(prev.length+1)*(4*q.length*b+4*w+20)+2*w+3*w+15

def loaderPrice (b w : ℕ) (q : Degree) (e : Degree) : ℕ :=
  2*(AddressSubtract.degreePairs b q e).length+w+2*w+5

def loadSize (b w : ℕ) (q e : Degree) (prev : CoeffTable) (tail out : List Bool) : ℕ :=
  AddressTerm.inputLength b w q e prev out + tail.length

theorem one_raw_term (b w : ℕ) (q : Degree) (m : Monomial) (prev : CoeffTable) (tail out : List Bool)
    (r : Reg) (hl : q.length=m.1.length) (hq : ∀ x∈q,x<2^b) (he : ∀ x∈m.1,x<2^b)
    (hprev : ∀ p∈prev,p.1.length=q.length ∧ ∀ x∈p.1,x<2^b) :
    ∃ n≤loaderPrice b w q m.1+1+termPrice b w q prev+
        10*(loadSize b w q m.1 prev tail out+3*termPrice b w q prev+1)+1,
      Ticks (TM2.step machine) n
        (input (rawTerm b w q m++tail) (AddressScan.records (AddressScan.degreeWords b prev)) out r)
        (input tail (AddressScan.records (AddressScan.degreeWords b prev)) (termOutput w prev q m++out) none) := by
  let table:=AddressScan.records (AddressScan.degreeWords b prev)
  let raw:=AddressSubtract.degreePairs b q m.1
  let word:=bits w m.2
  let before:=input (rawTerm b w q m++tail) table out r
  have hL:=AddressQueueLoad.load_raw_term raw w word tail table out r
  have hrel : Related loadLayout Phase.load loadFinish
      (AddressQueueLoad.cfg .next r (AddressQueueLoad.rawTerm raw w word++tail) [] [] [] table out) before :=
    ⟨rfl,rfl,load_project _⟩
  obtain ⟨s,hs,hsv,_⟩:=halt_to_next loadLayout Phase.load loadFinish
    AddressQueueLoad.machine machine (fun _=>rfl) hL hrel
  rw [load_project] at hsv
  subst s
  let loaded:=AddressQueueLoad.owners tail raw (List.replicate w false) word table out
  have hreset : TM2.step machine ⟨some .reset,some true,loaded⟩=
      some ⟨some (.term (.sub (.next true))),none,loaded⟩:=rfl
  obtain ⟨n,hn,r',z,hz,hout,htab⟩:=AddressTerm.encoded_term b w q m.1 prev m.2 out hl hq he hprev
  have hr' : Related termLayout Phase.term (fun _=>.drain (.clear 0))
      (AddressTerm.input b w q m.1 prev m.2 out) ⟨some (.term (.sub (.next true))),none,loaded⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change (loaded (some k)).map id=(AddressTerm.input b w q m.1 prev m.2 out).stk k
    rw [List.map_id]
    cases k <;> first | rfl | (rename_i j; cases j <;> rfl)
  obtain ⟨t,ht,htv,htf⟩:=halt_to_next termLayout Phase.term (fun _=>.drain (.clear 0))
    AddressTerm.machine machine (fun _=>rfl) hz hr'
  have hq' : t none=tail := htf none (by simp [termLayout])
  have hout' : t (some .stream)=termOutput w prev q m++out := by
    have hh:=congrFun htv AddressTerm.Bank.stream
    change (t (some .stream)).map id=z .stream at hh
    rw [List.map_id,hout] at hh
    have hm : (m.1,m.2)=m := Prod.eta m
    rw [hm] at hh
    rw [hh]
    unfold termOutput
    split <;> simp_all
  have ht' : t (some (.scan .table))=table := by
    have hh:=congrFun htv (AddressTerm.Bank.scan .table)
    change (t (some (.scan .table))).map id=z (.scan .table) at hh
    rw [List.map_id,htab] at hh
    exact hh
  have hb : Bounded loaded (loadSize b w q m.1 prev tail out) := by
    intro k
    cases k with
    | none => simp [loaded,AddressQueueLoad.owners,loadSize]
    | some k=>
      have hh:=AddressTerm.initial_bound b w q m.1 prev m.2 out k
      have eq : loaded (some k)=(AddressTerm.input b w q m.1 prev m.2 out).stk k := by
        cases k <;> first | rfl | (rename_i j;cases j <;> rfl)
      rw [eq]
      unfold loadSize
      omega
  have hb':Bounded t (loadSize b w q m.1 prev tail out+3*n):=boundRun ht hb
  obtain ⟨d,hd,hdr⟩:=AddressQueueDrain.clear_all t r' _ hb'
  have hreld : Related drainLayout Phase.drain (fun _=>.load .next)
      (AddressQueueDrain.active (.clear 0) r' t) ⟨some (.drain (.clear 0)),r',t⟩ :=
    ⟨rfl,rfl,drain_project _⟩
  obtain ⟨u,hu,huv,_⟩:=halt_to_next drainLayout Phase.drain (fun _=>.load .next)
    AddressQueueDrain.machine machine (fun _=>rfl) hdr hreld
  rw [drain_project,AddressQueueDrain.cleared_owners] at huv
  have heu : u=AddressQueueLoad.owners tail [] [] [] table (termOutput w prev q m++out) := by
    rw [huv]
    funext k
    cases k with
    | none=>exact hq'
    | some k=>cases k with
      | scan j=>cases j <;> first | rfl | exact ht'
      | stream=>exact hout'
      | raw | difference | multiplier | packetRev=>rfl
  rw [heu] at hu
  have h₁ : Ticks (TM2.step machine) (2*raw.length+w+2*word.length+5) before
        ⟨some .reset,some true,loaded⟩ := by simpa [loadFinish] using hs
  have hfin:=ticks_join (ticks_join (ticks_join h₁ (ticks_one hreset)) ht) hu
  refine ⟨_,?_,hfin⟩
  simp only [word,bits_length]
  unfold loaderPrice termPrice
  dsimp [raw]
  omega


def rawQueue (b w : ℕ) (q : Degree) (f : Factor) : List Bool :=
  f.flatMap (rawTerm b w q)++[false]

def emitQueue (w : ℕ) (prev : CoeffTable) (q : Degree) : Factor→List Bool→List Bool
  | [],out=>out
  | m::ms,out=>emitQueue w prev q ms (termOutput w prev q m++out)

theorem rawTerm_length (b w : ℕ) (q : Degree) (m : Monomial) :
    (rawTerm b w q m).length=loaderPrice b w q m.1-1 := by
  unfold rawTerm AddressQueueLoad.rawTerm loaderPrice
  simp [AddressPacket.bitField_length,CoeffLoad.unaryField,bits_length];omega

theorem termOutput_length (w : ℕ) (prev : CoeffTable) (q : Degree) (m : Monomial) :
    (termOutput w prev q m).length≤prev.length*w+3*w+4 := by
  unfold termOutput CoeffLoop.makeSpec
  cases hz : subtractDegree q m.1 with
  | none=>simp
  | some z=>
    cases hs : CoeffLoop.splitTable z prev with
    | none=>simp [hs]
    | some s=>
      have hpre : s.pre.length≤prev.length := by
        rw [(CoeffLoop.splitTable_some z prev s hs).1];simp
      have hh:=Nat.mul_le_mul_right w hpre
      simp [hs,CoeffLoad.packet,CoeffLoad.unaryField,AddressPacket.bitField_length,encodeRow_length,bits_length]
      omega

def queueBudget (b w : ℕ) (q : Degree) (prev : CoeffTable) (f : Factor) (out : List Bool) : ℕ :=
  (rawQueue b w q f).length + out.length + f.length*(prev.length*w+3*w+4) +
    (AddressScan.records (AddressScan.degreeWords b prev)).length + 2*w

def queueTick (b w : ℕ) (q : Degree) (prev : CoeffTable) (B : ℕ) : ℕ :=
  2*B+3*w+5+1+termPrice b w q prev+10*(2*B+3*termPrice b w q prev+1)+1

theorem queue_budget_mono (b w : ℕ) (q : Degree) (prev : CoeffTable) (m : Monomial) (ms : Factor) (out : List Bool) :
    queueBudget b w q prev ms (termOutput w prev q m++out)≤queueBudget b w q prev (m::ms) out := by
  have h:=termOutput_length w prev q m
  unfold queueBudget
  simp only [rawQueue,List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
  omega

theorem full_queue (b w : ℕ) (q : Degree) (prev : CoeffTable) (f : Factor) (out : List Bool) (r : Reg)
    (hq : ∀ x∈q,x<2^b)
    (hf : ∀ m∈f,m.1.length=q.length ∧ ∀ x∈m.1,x<2^b)
    (hp : ∀ p∈prev,p.1.length=q.length ∧ ∀ x∈p.1,x<2^b) :
    ∃ n≤f.length*queueTick b w q prev (queueBudget b w q prev f out)+3,
      Ticks (TM2.step machine) n
        (input (rawQueue b w q f) (AddressScan.records (AddressScan.degreeWords b prev)) out r)
        (output [] (AddressScan.records (AddressScan.degreeWords b prev)) (emitQueue w prev q f out)) := by
  induction f generalizing out r with
  | nil=>
    let tab:=AddressScan.records (AddressScan.degreeWords b prev)
    have ht:=AddressQueueLoad.load_end [] tab out r
    have hr : Related loadLayout Phase.load loadFinish
        (AddressQueueLoad.cfg .next r [false] [] [] [] tab out) (input [false] tab out r) :=
      ⟨rfl,rfl,load_project _⟩
    obtain ⟨s,hs,hsv,_⟩:=halt_to_next loadLayout Phase.load loadFinish AddressQueueLoad.machine machine
      (fun _=>rfl) ht hr
    rw [load_project] at hsv
    subst s
    have hlast : TM2.step machine ⟨some .done,some false,AddressQueueLoad.owners [] [] [] [] tab out⟩=
      some (output [] tab out):=rfl
    exact ⟨3,by simp,by simpa [rawQueue,emitQueue,loadFinish] using ticks_join hs (ticks_one hlast)⟩
  | cons m ms ih=>
    have hm:=hf m (by simp)
    have ht:=one_raw_term b w q m prev (rawQueue b w q ms) out r hm.1.symm hq hm.2 hp
    obtain ⟨n,hn,ht⟩:=ht
    obtain ⟨p,hp',hT⟩:=ih (termOutput w prev q m++out) none (fun x hx=>hf x (by simp [hx]))
    let B:=queueBudget b w q prev (m::ms) out
    have hmono:=queue_budget_mono b w q prev m ms out
    have hTick : queueTick b w q prev (queueBudget b w q prev ms (termOutput w prev q m++out))≤
        queueTick b w q prev B := by unfold queueTick;omega
    have hraw : (AddressSubtract.degreePairs b q m.1).length≤B := by
      have hh:=rawTerm_length b w q m
      unfold B queueBudget rawQueue
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      unfold loaderPrice at hh
      omega
    have hsize : loadSize b w q m.1 prev (rawQueue b w q ms) out≤2*B := by
      unfold loadSize AddressTerm.inputLength
      have hh : (rawQueue b w q ms).length≤(rawQueue b w q (m::ms)).length := by simp [rawQueue]
      have hbase : (rawQueue b w q ms).length+out.length+
          (AddressScan.records (AddressScan.degreeWords b prev)).length+2*w≤B := by
        dsimp [B,queueBudget];omega
      omega
    have hn' : n≤queueTick b w q prev B := by
      unfold queueTick
      unfold loaderPrice at hn
      omega
    have hP : p≤ms.length*queueTick b w q prev B+3 :=
      hp'.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hTick) 3)
    refine ⟨n+p,?_ ,?_⟩
    · change _≤(ms.length+1)*queueTick b w q prev B+3
      rw [Nat.add_mul,Nat.one_mul];omega
    · simpa [rawQueue,emitQueue,List.append_assoc] using ticks_join ht hT

theorem emitQueue_append (w : ℕ) (prev : CoeffTable) (q : Degree) (f g : Factor) (out : List Bool) :
    emitQueue w prev q (f++g) out=emitQueue w prev q g (emitQueue w prev q f out) := by
  induction f generalizing out with
  | nil=>rfl
  | cons m ms ih=>exact ih _

theorem emitQueue_reverse (w : ℕ) (prev : CoeffTable) (q : Degree) (f : Factor) (out : List Bool) :
    emitQueue w prev q f.reverse out=f.flatMap (termOutput w prev q)++out := by
  induction f generalizing out with
  | nil=>rfl
  | cons m ms ih=>
    rw [List.reverse_cons,emitQueue_append,ih]
    simp [emitQueue,List.append_assoc]

theorem termPackets_wire (w : ℕ) (prev : CoeffTable) (q : Degree) (f : Factor) :
    f.flatMap (termOutput w prev q)++[false]=CoeffLoop.encodedStream w (CoeffLoop.makeSpecs w prev q f) := by
  induction f with
  | nil=>rfl
  | cons m ms ih=>
    unfold CoeffLoop.makeSpecs at *
    simp only [List.flatMap_cons,List.filterMap_cons]
    cases hs : CoeffLoop.makeSpec w prev q m with
    | none=>simpa [termOutput,hs] using ih
    | some s=>
      have he : s.coeff=m.2 := by
        unfold CoeffLoop.makeSpec at hs
        cases hz : subtractDegree q m.1 with
        | none=>simp [hz] at hs
        | some z=>
          cases ht : CoeffLoop.splitTable z prev with
          | none=>simp [hz,ht] at hs
          | some t=>
            simp [hz,ht] at hs
            subst s
            rfl
      simp [termOutput,hs,CoeffLoop.encodedStream,he,List.append_assoc,ih]

theorem actual_entry_wire (b w : ℕ) (q : Degree) (prev : CoeffTable) (f : Factor)
    (hq : ∀ x∈q,x<2^b)
    (hf : ∀ m∈f,m.1.length=q.length ∧ ∀ x∈m.1,x<2^b)
    (hp : ∀ p∈prev,p.1.length=q.length ∧ ∀ x∈p.1,x<2^b) :
    ∃ n≤f.length*queueTick b w q prev (queueBudget b w q prev f.reverse [false])+3,
      Ticks (TM2.step machine) n
        (input (rawQueue b w q f.reverse) (AddressScan.records (AddressScan.degreeWords b prev)) [false] none)
        (output [] (AddressScan.records (AddressScan.degreeWords b prev))
          (CoeffLoop.encodedStream w (CoeffLoop.makeSpecs w prev q f))) := by
  obtain ⟨n,hn,ht⟩:=full_queue b w q prev f.reverse [false] none hq (by simpa using hf) hp
  refine ⟨n,by simpa using hn,?_⟩
  rw [emitQueue_reverse,termPackets_wire] at ht
  exact ht


open Turing.TM2to1
open CountedTapeShuttle (TapeCfg)
instance : Inhabited Phase := ⟨.load .next⟩

private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ ih ih' => exact ⟨ih,ih'⟩
  | goto _ => exact fun _ => Finset.mem_univ _
  | halt => trivial

theorem finite_support : ∃ S, TM1.Supports (tr machine) S := by
  have h : TM2.Supports machine Finset.univ := ⟨Finset.mem_univ _,fun _ _ => stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

def inputLength (b w : ℕ) (q : Degree) (prev : CoeffTable) (f : Factor) : ℕ :=
  (rawQueue b w q f.reverse).length+(AddressScan.records (AddressScan.degreeWords b prev)).length+1

theorem initial_bound (b w : ℕ) (q : Degree) (prev : CoeffTable) (f : Factor) :
    Bounded (input (rawQueue b w q f.reverse) (AddressScan.records (AddressScan.degreeWords b prev)) [false] none).stk
      (inputLength b w q prev f) := by
  intro k
  cases k with
  | none=>simp [input,AddressQueueLoad.owners,inputLength];omega
  | some k=>cases k with
    | scan j=>cases j with
      | table=>simp [input,AddressQueueLoad.owners,inputLength];omega
      | query | stride | saved | qwork | swork | offset=>simp [input,AddressQueueLoad.owners,inputLength]
    | raw | difference | multiplier | packetRev | stream=>simp [input,AddressQueueLoad.owners,inputLength]

def queueClock (b w : ℕ) (q : Degree) (prev : CoeffTable) (f : Factor) : ℕ :=
  let t:=f.length*queueTick b w q prev (queueBudget b w q prev f.reverse [false])+3
  let L:=inputLength b w q prev f
  t*(1+3*(2*(L+3*t)+3))

theorem actual_entry_wire_one_tape (b w : ℕ) (q : Degree) (prev : CoeffTable) (f : Factor)
    (hq : ∀ x∈q,x<2^b)
    (hf : ∀ m∈f,m.1.length=q.length ∧ ∀ x∈m.1,x<2^b)
    (hp : ∀ p∈prev,p.1.length=q.length ∧ ∀ x∈p.1,x<2^b) :
    ∃ z : TapeCfg Alphabet Phase Reg,∃ t≤queueClock b w q prev f,
      TrCfg (output [] (AddressScan.records (AddressScan.degreeWords b prev))
        (CoeffLoop.encodedStream w (CoeffLoop.makeSpecs w prev q f))) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputLength b w q prev f)
        (input (rawQueue b w q f.reverse) (AddressScan.records (AddressScan.degreeWords b prev)) [false] none)) z := by
  obtain ⟨n,hn,ht⟩:=actual_entry_wire b w q prev f hq hf hp
  have hB:=initial_bound b w q prev f
  obtain ⟨z,t,ht',hr,hT⟩:=translate_run machine ht (packedTape_related _ _ hB) _ 3 hB stack_calls
  refine ⟨z,t,ht'.trans ?_,hr,hT⟩
  unfold queueClock
  exact Nat.mul_le_mul hn (by omega)

end SharpSparseBases.Algorithm.Binary.AddressQueueLoop
