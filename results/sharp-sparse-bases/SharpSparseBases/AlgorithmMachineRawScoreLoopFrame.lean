module
public import SharpSparseBases.AlgorithmMachineRawScoreLoopOwners

/-! Physical bank frame invariants for the repeated raw score. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawScoreLoop
set_option synthInstance.maxSize 1000
open StackLinker

theorem packet_project (s : Bank→List Bool) (k : FieldPacket.Bank) :
    project packetLayout s k=s (packetSlot k) := by change (s (packetSlot k)).map id=_;simp
theorem score_project (v : Bool) (s : Bank→List Bool) (k : RawScore.Bank) :
    project (scoreLayout v) s k=s (scoreSlot v k) := by change (s (scoreSlot v k)).map id=_;simp
theorem retire_project (v : Bool) (s : Bank→List Bool) (k : RawRetire.Bank) :
    project (retireLayout v) s k=s (retireSlot v k) := by change (s (retireSlot v k)).map id=_;simp

theorem field_not_den (i : Fin 12) : fieldSlot i≠denominatorBank := by fin_cases i <;> decide
theorem retire_not_den (i : Fin 10) : retireField i≠denominatorBank := by fin_cases i <;> decide
theorem retire_not_result (i : Fin 10) : retireField i≠resultBank := by fin_cases i <;> decide
theorem retire_not_running (i : Fin 10) : retireField i≠runningBank := by fin_cases i <;> decide
theorem score_shadow_running (s : Bool) (b : RawScore.Bank) :
    (Sum.inl runningBank:Bank)≠scoreSlot s b := by
  unfold scoreSlot
  split
  · intro e;cases e
  · rename_i h
    intro e;exact h (Sum.inl.inj e).symm
theorem score_stream_frame (s : Bool) (b : RawScore.Bank) : stream≠scoreSlot s b := by
  unfold scoreSlot
  split <;> intro e <;> cases e
theorem score_other_acc (s k : Bool) (hk:k≠s) (b : RawScore.Bank) : accBank k≠scoreSlot s b := by
  unfold scoreSlot
  split
  · intro e;exact hk (Sum.inl.inj (Sum.inr.inj e))
  · intro e;cases e
theorem score_temp_frame (s : Bool) (b : RawScore.Bank) : retireTemp≠scoreSlot s b := by
  unfold scoreSlot
  split <;> intro e <;> cases e
theorem retire_outside (s : Bool) (k : RawScore.Bank) (hr:retireAt k=none) (ho:k≠resultBank)
    (b : RawRetire.Bank) : (Sum.inl k:Bank)≠retireSlot s b := by
  intro e
  cases b with
  | retired i=>
    have h:=Sum.inl.inj e
    rw [h,retireAt_slot] at hr
    contradiction
  | result=>exact ho (Sum.inl.inj e)
  | _=>cases e
theorem retire_stream_frame (s : Bool) (b : RawRetire.Bank) : stream≠retireSlot s b := by
  intro e;cases b <;> cases e
theorem retire_other_acc (s k : Bool) (hk:k≠s) (b : RawRetire.Bank) : accBank k≠retireSlot s b := by
  intro e
  cases b with
  | running=>exact hk (Sum.inl.inj (Sum.inr.inj e))
  | _=>cases e

theorem split_index (ds : List ℕ) (i : ℕ) (hi:i<ds.length) :
    ∃ pre post target,ds=pre++target::post ∧ pre.length=i := by
  induction ds generalizing i with
  | nil=>simp at hi
  | cons a ds ih=>
    cases i with
    | zero=>exact ⟨[],ds,a,rfl,rfl⟩
    | succ i=>
      obtain ⟨pre,post,target,h₁,h₂⟩:=ih i (by simp at hi;omega)
      exact ⟨a::pre,post,target,by simp [h₁],by simp [h₂]⟩

end SharpSparseBases.Algorithm.Binary.RawScoreLoop
