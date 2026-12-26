module
public import SharpSparseBases.AlgorithmMachineGridBMachine
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridBMachine
open Turing ConditionalTM2 StackLinker
def rootReady (w N:ℕ) (x:List Bool):GridRootMachine.Bank→List Bool:=rootFrame (bits w N) (bits w 1) x
def blankPower:FixedPower.Bank→List Bool:=powFrame [] [] []
def start (w N T:ℕ):Host→List Bool:=words (rootReady w N []) 0 0 0 blankPower (UnaryFloorDiv.tok T) (bits w 0) []
theorem root_run (k a w N T:ℕ) (hk:0<k) (hN:0<N) (hNw:N<2^w) (h1:1<2^w) (hfit:N^k<2^w):
    ∃ t≤2*w+5+N*GridRootMachine.scanPrice k w+1,Ticks (TM2.step (machine k a)) t
      (cfg (some (.root (.copy false (.copy .take)))) none (start w N T))
      (cfg (some .shift) none (words (rootReady w N (bits w (ceilRoot k N))) 0 0 0 blankPower (UnaryFloorDiv.tok T) (bits w 0) [])):=by
  obtain ⟨t,ht,h⟩:=GridRootMachine.encoded_root k w N hk hN hNw h1 hfit
  refine ⟨t,ht,?_⟩
  apply liftExact k a rootLayout Phase.root (fun _=>.shift) (GridRootMachine.machine k) (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _=_;rw [List.map_id];rfl
  · funext j;change List.map id _=_;rw [List.map_id];rfl
  · intro j hj;cases j with
    | inr j=>rfl
    | inl j=>cases j with
      | root j=>exact False.elim (hj j rfl)
      | ext j=>cases j <;> rfl
      | _=>rfl
theorem shift_run (k a w N T x:ℕ):
    Ticks (TM2.step (machine k a)) 1
      (cfg (some .shift) none (words (rootReady w N (bits w x)) 0 0 0 blankPower (UnaryFloorDiv.tok T) (bits w 0) []))
      (cfg (some (.reverse .move)) none (words (rootReady w N (false::bits w x)) 0 0 0 blankPower (UnaryFloorDiv.tok T) (bits w 0) [])):=by
  apply ticks_one
  simp [TM2.step,TM2.stepAux,machine,cfg,GridInitCommand.owners,rootWord,words,rootReady,rootFrame,GridRootMachine.words,GridRootMachine.factor,FixedPower.owners]
  funext j;cases j with
  | inr j=>rfl
  | inl j=>cases j with
    | root j=>cases j with
      | inr j=>rfl
      | inl j=>cases j with
        | inr j=>cases j <;> rfl
        | inl j=>cases j with
          | inl j=>cases j <;> rfl
          | inr j=>cases j <;> rfl
    | ext j=>cases j <;> rfl
    | _=>rfl
theorem reverse_run (k a w N T:ℕ) (x:List Bool):
    Ticks (TM2.step (machine k a)) (x.length+2)
      (cfg (some (.reverse .move)) none (words (rootReady w N x) 0 0 0 blankPower (UnaryFloorDiv.tok T) (bits w 0) []))
      (cfg (some (.decode .next)) none (words (rootReady w N []) 0 0 0 blankPower (UnaryFloorDiv.tok T) (bits w 0) x.reverse)):=by
  have h:=ReverseMove.encoded x [] none
  simp only [List.append_nil] at h
  apply liftExact k a reverseLayout Phase.reverse (fun _=>.decode .next) ReverseMove.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,reverseLayout,reverseSlot,GridInitCommand.owners,words,rootReady,rootFrame,rootWord,GridRootMachine.factor,GridRootMachine.words,FixedPower.owners,ReverseMove.cfg,ReverseMove.owners]
  · funext j;cases j <;> simp [project,reverseLayout,reverseSlot,GridInitCommand.owners,words,rootReady,rootFrame,rootWord,GridRootMachine.factor,GridRootMachine.words,FixedPower.owners,ReverseMove.owners]
  · intro j hj;cases j with
    | inr j=>rfl
    | inl j=>cases j with
      | root j=>cases j with
        | inr j=>rfl
        | inl j=>cases j with
          | inr j=>cases j <;> rfl
          | inl j=>cases j with
            | inl j=>cases j <;> first | rfl | exact False.elim (hj .word rfl)
            | inr j=>cases j <;> rfl
      | ext j=>cases j <;> first | rfl | exact False.elim (hj .out rfl)
      | _=>rfl
theorem doubled_bits (w x:ℕ):bits (w+1) (2*x)=false::bits w x:=by
  simp [bits,Nat.mul_mod_right]
theorem decode_run (k a w N T x:ℕ) (hx:x<2^w):
    ∃ t≤(w+1)*(3*(2*x)+4)+2,Ticks (TM2.step (machine k a)) t
      (cfg (some (.decode .next)) none (words (rootReady w N []) 0 0 0 blankPower (UnaryFloorDiv.tok T) (bits w 0) (false::bits w x).reverse))
      (cfg (some (.copy .T (.copy .take))) none (words (rootReady w N []) 0 (2*x) 0 blankPower (UnaryFloorDiv.tok T) (bits w 0) [])):=by
  have hfit:2*x<2^(w+1):=by rw [pow_succ];omega
  obtain ⟨t,ht,h⟩:=BinaryUnaryCount.encoded_count (w+1) (2*x) hfit
  refine ⟨t,ht,?_⟩
  apply liftExact k a decodeLayout Phase.decode (fun _=>.copy .T (.copy .take)) BinaryUnaryCount.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,decodeLayout,decodeSlot,GridInitCommand.owners,words,UnaryFloorDiv.owners,UnaryFloorDiv.tok,BinaryUnaryCount.input,BinaryUnaryCount.cfg,BinaryUnaryCount.owners,doubled_bits]
  · funext j;cases j <;> simp [project,decodeLayout,decodeSlot,GridInitCommand.owners,words,UnaryFloorDiv.owners,UnaryFloorDiv.tok,BinaryUnaryCount.owners]
  · intro j hj;cases j with
    | inr j=>rfl
    | inl j=>cases j with
      | ext j=>cases j <;> first | rfl | exact False.elim (hj .word rfl)
      | div j=>cases j <;> first | rfl | exact False.elim (hj .count rfl)
      | _=>rfl
end SharpSparseBases.Algorithm.Binary.GridBMachine
