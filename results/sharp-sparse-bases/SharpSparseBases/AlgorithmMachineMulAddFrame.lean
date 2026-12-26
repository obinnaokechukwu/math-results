module
public import SharpSparseBases.AlgorithmMachineMulAddTape

/-! # Owner-exact multiply-accumulate endpoint for restart.
All source child owners, not just the result, are identified. The
retained multiplier factor is still physically present and must be
drained by a later restart. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.MulAdd
open Turing
open ConditionalTM2 (Ticks ticks_join)
open StackLinker

def afterMul (w x y a : ℕ) : ∀ b,List (Alphabet b) :=
  owners (MultiplicationTM2.bank
    ⟨.done,[],bits w y,bits w (x*y),[],[],MultiplicationMachine.cleanInner⟩)
    (bits w a) [] [] [] []

def afterPacket (w x y a : ℕ) : ∀ b,List (Alphabet b) :=
  owners (MultiplicationTM2.bank
    ⟨.done,[],bits w y,[],[],[],MultiplicationMachine.cleanInner⟩)
    [] [] (ConditionalMachine.interleave (bits w (x*y)) (bits w a)) [] []

def afterAdd (w x y a : ℕ) : ∀ b,List (Alphabet b) :=
  owners (MultiplicationTM2.bank
    ⟨.done,[],bits w y,[],[],[],MultiplicationMachine.cleanInner⟩)
    [] [] [] [] (bits w (x*y+a))

private theorem mul_projection (s : ∀ b,List (Alphabet b)) (b : MultiplicationTM2.Bank) :
    project mulLayout s b=s (.mul b) := by
  change (s (.mul b)).map id=_
  simp

theorem mul_stage_all (w x y a : ℕ) (hx : x<2^w) (hy : y<2^w) (hxy : x*y<2^w) :
    ∃ n≤20*w^2+17*w+4,∃ v,
      Ticks (TM2.step machine) n (input w x y a) ⟨some (.pack .first),v,afterMul w x y a⟩ := by
  obtain ⟨n,hn,v,ht⟩:=MultiplicationTM2.encoded_product w x y hx hy hxy none
  have hr : Related mulLayout Phase.mul (fun _=>.pack .first)
      (MultiplicationTM2.encodedInput w x y) (input w x y a) := by
    refine ⟨rfl,rfl,?_⟩
    funext b
    rw [mul_projection]
    rfl
  obtain ⟨s,hs,hview,hframe⟩:=halt_to_next mulLayout Phase.mul (fun _=>.pack .first)
    MultiplicationTM2.machine machine (fun _=>rfl) ht hr
  have he : s=afterMul w x y a := by
    funext b
    cases b with
    | mul k=>
      have he:=congrFun hview k
      rw [mul_projection] at he
      exact he
    | running=>exact hframe _ (by intro k;change Bank.running≠Bank.mul k;intro h;cases h)
    | work=>exact hframe _ (by intro k;change Bank.work≠Bank.mul k;intro h;cases h)
    | addPacket=>exact hframe _ (by intro k;change Bank.addPacket≠Bank.mul k;intro h;cases h)
    | addScratch=>exact hframe _ (by intro k;change Bank.addScratch≠Bank.mul k;intro h;cases h)
    | result=>exact hframe _ (by intro k;change Bank.result≠Bank.mul k;intro h;cases h)
  exact ⟨n,hn,v,he ▸ hs⟩

private theorem pack_projection (s : ∀ b,List (Alphabet b)) (b : Packet.Bank) :
    project packLayout s b=s (packSlot b) := by
  change (s (packSlot b)).map id=_
  simp

theorem packet_stage_all (w x y a : ℕ) (v : Register) :
    Ticks (TM2.step machine) (4*w+3) ⟨some (.pack .first),v,afterMul w x y a⟩
      ⟨some (.add (.read true)),none,afterPacket w x y a⟩ := by
  let u:=bits w (x*y)
  let z:=bits w a
  have hpackRun:=Packet.packet_run u z (by simp [u,z,bits_length]) v
  have hrel : Related packLayout Phase.pack (fun _=>.add (.read true))
      (Packet.cfg (some .first) v u z [] []) ⟨some (.pack .first),v,afterMul w x y a⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext b
    rw [pack_projection]
    cases b <;> rfl
  obtain ⟨s,hs,hview,hframe⟩:=halt_to_next packLayout Phase.pack (fun _=>.add (.read true))
    Packet.machine machine (fun _=>rfl) hpackRun hrel
  have he : s=afterPacket w x y a := by
    funext b
    cases b with
    | mul k=>
      cases k with
      | accumulator=>
        have h:=congrFun hview Packet.Bank.x
        rw [pack_projection] at h
        exact h
      | _=>
        apply hframe
        intro k
        cases k <;> first | decide | (rename_i j; cases j <;> decide)
    | running=>
      have h:=congrFun hview Packet.Bank.y
      rw [pack_projection] at h
      exact h
    | work=>
      have h:=congrFun hview Packet.Bank.work
      rw [pack_projection] at h
      exact h
    | addPacket=>
      have h:=congrFun hview Packet.Bank.out
      rw [pack_projection] at h
      exact h
    | addScratch=>exact hframe _ (by intro k;cases k <;> decide)
    | result=>exact hframe _ (by intro k;cases k <;> decide)
  rw [he] at hs
  simpa [u,bits_length] using hs

private theorem add_projection (s : ∀ b,List (Alphabet b)) (b : AdditionTM2.Bank) :
    project addLayout s b=s (addSlot b) := by
  change (s (addSlot b)).map id=_
  simp

theorem add_stage_all (w x y a : ℕ) (h : x*y+a<2^w) :
    ∃ n≤5*w+3,∃ v,
      Ticks (TM2.step machine) n ⟨some (.add (.read true)),none,afterPacket w x y a⟩
        ⟨some .done,v,afterAdd w x y a⟩ := by
  let p:=ConditionalMachine.interleave (bits w (x*y)) (bits w a)
  obtain ⟨n,hn,v,ht⟩:=AdditionTM2.encoded_addition w (x*y) a h
  have hr : Related addLayout Phase.add (fun _=>.done) (AdditionTM2.input p)
      ⟨some (.add (.read true)),none,afterPacket w x y a⟩ := by
    rw [AdditionTM2.input_eq]
    refine ⟨rfl,rfl,?_⟩
    funext b
    rw [add_projection]
    cases b <;> rfl
  obtain ⟨s,hs,hview,hframe⟩:=halt_to_next addLayout Phase.add (fun _=>.done)
    AdditionTM2.machine machine (fun _=>rfl) ht hr
  have he : s=afterAdd w x y a := by
    funext b
    cases b with
    | mul k=>exact hframe _ (by intro j;cases j <;> simp [addLayout,addSlot])
    | running=>exact hframe _ (by intro j;cases j <;> decide)
    | work=>exact hframe _ (by intro j;cases j <;> decide)
    | addPacket=>
      have hh:=congrFun hview AdditionTM2.Bank.input
      rw [add_projection] at hh
      exact hh
    | addScratch=>
      have hh:=congrFun hview AdditionTM2.Bank.acc
      rw [add_projection] at hh
      exact hh
    | result=>
      have hh:=congrFun hview AdditionTM2.Bank.output
      rw [add_projection] at hh
      exact hh
  exact ⟨n,hn,v,he ▸ hs⟩

theorem multiply_accumulate_all (w x y a : ℕ) (hx : x<2^w) (hy : y<2^w)
    (h : x*y+a<2^w) :
    ∃ n≤20*w^2+26*w+11,∃ v,
      Ticks (TM2.step machine) n (input w x y a) ⟨none,v,afterAdd w x y a⟩ := by
  obtain ⟨n,hn,v,ht⟩:=mul_stage_all w x y a hx hy (by omega)
  obtain ⟨m,hm,r,hs⟩:=add_stage_all w x y a h
  have hp:=packet_stage_all w x y a v
  have hh : TM2.step machine ⟨some .done,r,afterAdd w x y a⟩=
      some ⟨none,r,afterAdd w x y a⟩ := rfl
  exact ⟨_,by omega,r,ticks_join (ticks_join (ticks_join ht hp) hs) (ConditionalTM2.ticks_one hh)⟩

end SharpSparseBases.Algorithm.Binary.MulAdd
