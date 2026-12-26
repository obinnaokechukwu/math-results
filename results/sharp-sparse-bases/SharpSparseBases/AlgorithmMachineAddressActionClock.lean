module
public import SharpSparseBases.AlgorithmMachineAddressAction

/-! Explicit polynomial clock for the actual serialized action controller.
The bound includes growth of the emitted packets, the retained input
suffix, and the physical table; no constant-time access or output. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AddressAction
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

def packetMax (w : ℕ) (prev : CoeffTable) : ℕ := prev.length*w+3*w+4
def chunkMax (w M : ℕ) (prev : CoeffTable) : ℕ := M*packetMax w prev+1
def termMajorant (b w d : ℕ) (prev : CoeffTable) : ℕ :=
  (4*b+2)*d+3+(prev.length+1)*(4*d*b+4*w+20)+2*w+3*w+15
def budgetMajorant (b w M N O : ℕ) (prev : CoeffTable) : ℕ :=
  N+O+M*packetMax w prev+(AddressScan.records (AddressScan.degreeWords b prev)).length+2*w
def tickMajorant (b w d M N O : ℕ) (prev : CoeffTable) : ℕ :=
  let B:=budgetMajorant b w M N O prev
  let P:=termMajorant b w d prev
  2*B+3*w+5+1+P+10*(2*B+3*P+1)+1
def actionMajorant (b w d M N O : ℕ) (prev : CoeffTable) : ℕ :=
  M*tickMajorant b w d M N O prev+4

def sizeOK (d M : ℕ) : Action→Prop
  | .marker _=>True
  | .entry q f=>q.length≤d ∧ f.length≤M



private theorem term_chunks_length (w : ℕ) (prev : CoeffTable) (q : Degree) (f : Factor) :
    (f.flatMap (AddressQueueLoop.termOutput w prev q)).length≤f.length*packetMax w prev := by
  induction f with
  | nil=>simp
  | cons m ms ih=>
    have hm:=AddressQueueLoop.termOutput_length w prev q m
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    unfold packetMax at *
    omega

theorem chunk_bound (w d M : ℕ) (prev : CoeffTable) (a : Action) (h : sizeOK d M a) :
    (chunk w prev a).length≤chunkMax w M prev := by
  cases a with
  | marker x=>simp [chunk,chunkMax]
  | entry q f=>
    have hf : f.length≤M:=h.2
    have hall := term_chunks_length w prev q f
    exact (hall.trans (Nat.mul_le_mul_right _ hf)).trans (by unfold chunkMax;omega)

theorem step_price_bound (b w d M N O : ℕ) (prev : CoeffTable)
    (a : Action) (tail out : List Bool) (ha : sizeOK d M a)
    (hN : (actionWire b w a++tail).length≤N) (hO : out.length≤O) :
    stepPrice b w prev a tail out≤actionMajorant b w d M N O prev := by
  cases a with
  | marker x=>simp [stepPrice,actionMajorant]
  | entry q f=>
    obtain ⟨hd,hM⟩:=ha
    have hb : AddressQueueLoop.queueBudget b w q prev f.reverse out+tail.length≤
        budgetMajorant b w M N O prev := by
      simp only [actionWire,List.length_append,List.length_cons] at hN
      have hm:=Nat.mul_le_mul_right (packetMax w prev) hM
      unfold budgetMajorant AddressQueueLoop.queueBudget
      simp only [List.length_reverse,packetMax] at hm ⊢
      omega
    have hP : AddressQueueLoop.termPrice b w q prev≤termMajorant b w d prev := by
      have h₁:=Nat.mul_le_mul_left (4*b+2) hd
      have h₂:=Nat.mul_le_mul_right b (Nat.mul_le_mul_left 4 hd)
      have h₃ : (prev.length+1)*(4*q.length*b+4*w+20)≤(prev.length+1)*(4*d*b+4*w+20) :=
        Nat.mul_le_mul_left _ (by omega)
      unfold AddressQueueLoop.termPrice termMajorant
      omega
    have hT : AddressQueueLoop.queueTick b w q prev
        (AddressQueueLoop.queueBudget b w q prev f.reverse out+tail.length)≤
        tickMajorant b w d M N O prev := by
      unfold AddressQueueLoop.queueTick tickMajorant
      dsimp only
      omega
    unfold stepPrice actionMajorant
    exact Nat.add_le_add_right (Nat.mul_le_mul hM hT) 4

theorem price_bound (b w d M N O : ℕ) (prev : CoeffTable) (as : List Action) (out : List Bool)
    (ha : ∀ a∈as,sizeOK d M a) (hN : (actionsWire b w as).length≤N)
    (hO : out.length+as.length*chunkMax w M prev≤O) :
    price b w prev as out≤as.length*actionMajorant b w d M N O prev+3 := by
  induction as generalizing out with
  | nil=>simp [price]
  | cons a as ih=>
    have hn : (actionWire b w a++actionsWire b w as).length≤N := by
      simpa [actionsWire,List.append_assoc] using hN
    have ht : (actionsWire b w as).length≤N := by simp only [List.length_append] at hn;omega
    have ho : out.length≤O := by omega
    have hstep:=step_price_bound b w d M N O prev a (actionsWire b w as) out (ha a (by simp)) hn ho
    have hchunk:=chunk_bound w d M prev a (ha a (by simp))
    have hcons : (chunk w prev a++out).length+as.length*chunkMax w M prev≤O := by
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at hO
      simp only [List.length_append]
      omega
    have hi:=ih (chunk w prev a++out) (fun x hx=>ha x (by simp [hx])) ht hcons
    simp only [price,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

instance : Inhabited Phase := ⟨.next⟩

private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ ih ih' => exact ⟨ih,ih'⟩
  | goto _ => exact fun _ => Finset.mem_univ _
  | halt => trivial

theorem finite_support : ∃ S, TM1.Supports (tr machine) S := by
  have h : TM2.Supports machine Finset.univ := ⟨Finset.mem_univ _,fun _ _ => stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

def inputLength (b w : ℕ) (prev : CoeffTable) (as : List Action) (out : List Bool) : ℕ :=
  (actionsWire b w as).length+(AddressScan.records (AddressScan.degreeWords b prev)).length+out.length

theorem input_bound (b w : ℕ) (prev : CoeffTable) (as : List Action) (out : List Bool) :
    Bounded (input (actionsWire b w as) (AddressScan.records (AddressScan.degreeWords b prev)) out none).stk
      (inputLength b w prev as out) := by
  intro k
  cases k with
  | none=>simp [input,active,AddressQueueLoad.owners,inputLength];omega
  | some k=>cases k with
    | scan j=>cases j with
      | table=>simp [input,active,AddressQueueLoad.owners,inputLength];omega
      | query | stride | saved | qwork | swork | offset=>simp [input,active,AddressQueueLoad.owners,inputLength]
    | stream=>simp [input,active,AddressQueueLoad.owners,inputLength]
    | raw | difference | multiplier | packetRev=>simp [input,active,AddressQueueLoad.owners,inputLength]

def actionClock (b w d M : ℕ) (prev : CoeffTable) (as : List Action) (out : List Bool) : ℕ :=
  let N:=(actionsWire b w as).length
  let O:=out.length+as.length*chunkMax w M prev
  let t:=as.length*actionMajorant b w d M N O prev+3
  let L:=inputLength b w prev as out
  t*(1+3*(2*(L+3*t)+3))

theorem actions_one_tape (b w d M : ℕ) (prev : CoeffTable) (as : List Action) (out : List Bool)
    (hv : ∀ a∈as,valid b prev a) (hs : ∀ a∈as,sizeOK d M a) :
    ∃ z : TapeCfg Alphabet Phase Reg,∃ t≤actionClock b w d M prev as out,
      TrCfg (output [] (AddressScan.records (AddressScan.degreeWords b prev)) (emit w prev as out)) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputLength b w prev as out)
        (input (actionsWire b w as) (AddressScan.records (AddressScan.degreeWords b prev)) out none)) z := by
  obtain ⟨n,hn,ht⟩:=full_actions b w prev as out none hv
  have hB:=input_bound b w prev as out
  obtain ⟨z,t,ht',hr,hT⟩:=translate_run machine ht (packedTape_related _ _ hB) _ 3 hB stack_calls
  have hp:=price_bound b w d M (actionsWire b w as).length
    (out.length+as.length*chunkMax w M prev) prev as out hs le_rfl le_rfl
  have hn':=hn.trans hp
  refine ⟨z,t,ht'.trans ?_,hr,hT⟩
  unfold actionClock
  exact Nat.mul_le_mul hn' (by omega)

end SharpSparseBases.Algorithm.Binary.AddressAction
