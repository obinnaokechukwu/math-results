module
public import SharpSparseBases.AlgorithmMachineAddressQueueLoop

/-! Whole repeated raw entry execution with a physically retained serial
suffix. Used when row and factor commands follow the current entry. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AddressQueueLoop
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler StackLinker

theorem full_queue_tail (b w : ℕ) (q : Degree) (prev : CoeffTable) (f : Factor) (tail out : List Bool) (r : Reg)
    (hq : ∀ x∈q,x<2^b)
    (hf : ∀ m∈f,m.1.length=q.length ∧ ∀ x∈m.1,x<2^b)
    (hp : ∀ p∈prev,p.1.length=q.length ∧ ∀ x∈p.1,x<2^b) :
    ∃ n≤f.length*queueTick b w q prev (queueBudget b w q prev f out+tail.length)+3,
      Ticks (TM2.step machine) n
        (input (rawQueue b w q f++tail) (AddressScan.records (AddressScan.degreeWords b prev)) out r)
        (output tail (AddressScan.records (AddressScan.degreeWords b prev)) (emitQueue w prev q f out)) := by
  induction f generalizing out r with
  | nil=>
    let tab:=AddressScan.records (AddressScan.degreeWords b prev)
    have ht:=AddressQueueLoad.load_end tail tab out r
    have hproj (s : Bank→List Bool) : project loadLayout s=s := by
      funext k;change (s k).map id=s k;simp
    have hr : Related loadLayout Phase.load loadFinish
        (AddressQueueLoad.cfg .next r (false::tail) [] [] [] tab out) (input (false::tail) tab out r) :=
      ⟨rfl,rfl,hproj _⟩
    obtain ⟨s,hs,hsv,_⟩:=halt_to_next loadLayout Phase.load loadFinish AddressQueueLoad.machine machine
      (fun _=>rfl) ht hr
    rw [hproj] at hsv
    subst s
    have hlast : TM2.step machine ⟨some .done,some false,AddressQueueLoad.owners tail [] [] [] tab out⟩=
      some (output tail tab out):=rfl
    exact ⟨3,by simp,by simpa [rawQueue,emitQueue,loadFinish] using ticks_join hs (ticks_one hlast)⟩
  | cons m ms ih=>
    have hm:=hf m (by simp)
    obtain ⟨n,hn,ht⟩:=one_raw_term b w q m prev (rawQueue b w q ms++tail) out r hm.1.symm hq hm.2 hp
    obtain ⟨p,hp',hT⟩:=ih (termOutput w prev q m++out) none (fun x hx=>hf x (by simp [hx]))
    let B:=queueBudget b w q prev (m::ms) out+tail.length
    have hmono:=queue_budget_mono b w q prev m ms out
    have hTick : queueTick b w q prev (queueBudget b w q prev ms (termOutput w prev q m++out)+tail.length)≤
        queueTick b w q prev B := by unfold queueTick;omega
    have hraw : (AddressSubtract.degreePairs b q m.1).length≤B := by
      have hh:=rawTerm_length b w q m
      unfold B queueBudget rawQueue
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      unfold loaderPrice at hh
      omega
    have hsize : loadSize b w q m.1 prev (rawQueue b w q ms++tail) out≤2*B := by
      unfold loadSize AddressTerm.inputLength
      have hh : (rawQueue b w q ms).length≤(rawQueue b w q (m::ms)).length := by simp [rawQueue]
      have hbase : (rawQueue b w q ms).length+tail.length+out.length+
          (AddressScan.records (AddressScan.degreeWords b prev)).length+2*w≤B := by
        dsimp [B,queueBudget];omega
      simp only [List.length_append]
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

theorem actual_entry_prefix (b w : ℕ) (q : Degree) (prev : CoeffTable) (f : Factor) (tail out : List Bool) (r : Reg)
    (hq : ∀ x∈q,x<2^b)
    (hf : ∀ m∈f,m.1.length=q.length ∧ ∀ x∈m.1,x<2^b)
    (hp : ∀ p∈prev,p.1.length=q.length ∧ ∀ x∈p.1,x<2^b) :
    ∃ n≤f.length*queueTick b w q prev (queueBudget b w q prev f.reverse out+tail.length)+3,
      Ticks (TM2.step machine) n
        (input (rawQueue b w q f.reverse++tail) (AddressScan.records (AddressScan.degreeWords b prev)) out r)
        (output tail (AddressScan.records (AddressScan.degreeWords b prev))
          (f.flatMap (termOutput w prev q)++out)) := by
  obtain ⟨n,hn,ht⟩:=full_queue_tail b w q prev f.reverse tail out r hq (by simpa using hf) hp
  refine ⟨n,by simpa using hn,?_⟩
  rw [emitQueue_reverse] at ht
  exact ht

end SharpSparseBases.Algorithm.Binary.AddressQueueLoop
