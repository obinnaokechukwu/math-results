module
public import SharpSparseBases.AlgorithmMachineGridBRootTrace
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridBMachine
open Turing ConditionalTM2 StackLinker
theorem copy_run (k a:ℕ) (c:Copy) (s:Host→List Bool) (h:s (cmd c).dst=[]):
    ∃ t≤2*(s (cmd c).src).length+5,Ticks (TM2.step (machine k a)) t
      (cfg (some (.copy c (.copy .take))) none s)
      (cfg (some (copyNext c)) none (Function.update s (cmd c).dst (s (cmd c).src))):=by
  obtain ⟨t,ht,hc⟩:=GridInitCommand.encoded (cmd c) s none h (by cases c <;> intro e <;> cases e)
  have hs:GridInitCommand.start (cmd c).kind=.copy .take:=by cases c <;> rfl
  have hv:GridInitCommand.value (cmd c).kind (s (cmd c).src)=s (cmd c).src:=by cases c <;> rfl
  rw [hs,hv] at hc
  refine ⟨t,ht,?_⟩
  apply liftExact k a copyLayout (Phase.copy c) (fun _=>copyNext c) (GridInitCommand.machine (cmd c)) (fun _=>rfl) hc
  · refine ⟨rfl,rfl,?_⟩;funext j;change (GridInitCommand.owners s j).map id=_;simp [GridInitCommand.cfg]
  · funext j;change (GridInitCommand.owners (Function.update s (cmd c).dst (s (cmd c).src)) j).map id=_;simp
  · intro j hj;exact False.elim (hj j rfl)
theorem copy_T (k a w N T D:ℕ):
    ∃ t≤2*T+5,Ticks (TM2.step (machine k a)) t
      (cfg (some (.copy .T (.copy .take))) none (words (rootReady w N []) 0 D 0 blankPower (UnaryFloorDiv.tok T) (bits w 0) []))
      (cfg (some (.divide .start)) none (words (rootReady w N []) T D 0 blankPower (UnaryFloorDiv.tok T) (bits w 0) [])):=by
  let s:=words (rootReady w N []) 0 D 0 blankPower (UnaryFloorDiv.tok T) (bits w 0) []
  obtain ⟨t,ht,h⟩:=copy_run k a .T s rfl
  have he:Function.update s (cmd .T).dst (s (cmd .T).src)=words (rootReady w N []) T D 0 blankPower (UnaryFloorDiv.tok T) (bits w 0) []:=by
    funext j;cases j with
    | div j=>cases j <;> rfl
    | ext j=>cases j <;> rfl
    | _=>rfl
  rw [he] at h
  exact ⟨t,by simpa [s,cmd,words,UnaryFloorDiv.tok] using ht,h⟩
theorem floor_run (k a w N T D:ℕ) (hD:0<D):
    ∃ t≤(T+1)*(3*D+5)+1,Ticks (TM2.step (machine k a)) t
      (cfg (some (.divide .start)) none (words (rootReady w N []) T D 0 blankPower (UnaryFloorDiv.tok T) (bits w 0) []))
      (cfg (some (.copy .zero (.copy .take))) none (words (rootReady w N []) 0 D (T/D) blankPower (UnaryFloorDiv.tok T) (bits w 0) [])):=by
  obtain ⟨t,ht,h⟩:=UnaryFloorDiv.encoded_floor T D hD
  refine ⟨t,ht,?_⟩
  apply liftExact k a divLayout Phase.divide (fun _=>.copy .zero (.copy .take)) UnaryFloorDiv.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _=_;rw [List.map_id];rfl
  · funext j;change List.map id _=_;rw [List.map_id];rfl
  · intro j hj;cases j with
    | inr j=>rfl
    | inl j=>cases j with
      | div j=>exact False.elim (hj j rfl)
      | ext j=>cases j <;> rfl
      | _=>rfl
theorem copy_zero (k a w N T D q:ℕ):
    ∃ t≤2*w+5,Ticks (TM2.step (machine k a)) t
      (cfg (some (.copy .zero (.copy .take))) none (words (rootReady w N []) 0 D q blankPower (UnaryFloorDiv.tok T) (bits w 0) []))
      (cfg (some (.convert .next)) none (words (rootReady w N []) 0 D q (powFrame (bits w 0) [] []) (UnaryFloorDiv.tok T) (bits w 0) [])):=by
  let s:=words (rootReady w N []) 0 D q blankPower (UnaryFloorDiv.tok T) (bits w 0) []
  obtain ⟨t,ht,h⟩:=copy_run k a .zero s rfl
  have he:Function.update s (cmd .zero).dst (s (cmd .zero).src)=words (rootReady w N []) 0 D q (powFrame (bits w 0) [] []) (UnaryFloorDiv.tok T) (bits w 0) []:=by
    funext j;cases j with
    | power j=>cases j with
      | inl j=>cases j <;> rfl
      | inr j=>cases j <;> rfl
    | ext j=>cases j <;> rfl
    | _=>rfl
  rw [he] at h
  exact ⟨t,by simpa [s,cmd,words,bits_length] using ht,h⟩
theorem convert_run (k a w N T D q:ℕ) (hq:q<2^w):
    Ticks (TM2.step (machine k a)) (q*(2*w+3)+2)
      (cfg (some (.convert .next)) none (words (rootReady w N []) 0 D q (powFrame (bits w 0) [] []) (UnaryFloorDiv.tok T) (bits w 0) []))
      (cfg (some (.copy .one (.copy .take))) none (words (rootReady w N []) 0 D 0 (powFrame (bits w q) [] []) (UnaryFloorDiv.tok T) (bits w 0) [])):=by
  have h:=UnaryBinary.encoded_convert w q none hq
  apply liftExact k a convertLayout Phase.convert (fun _=>.copy .one (.copy .take)) UnaryBinary.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,convertLayout,convertSlot,GridInitCommand.owners,words,powFrame,baseWord,FixedPower.owners,UnaryFloorDiv.owners,UnaryFloorDiv.tok,UnaryBinary.cfg,UnaryBinary.owners]
  · funext j;cases j <;> simp [project,convertLayout,convertSlot,GridInitCommand.owners,words,powFrame,baseWord,FixedPower.owners,UnaryFloorDiv.owners,UnaryFloorDiv.tok,UnaryBinary.owners]
  · intro j hj;cases j with
    | inr j=>rfl
    | inl j=>cases j with
      | div j=>cases j <;> first | rfl | exact False.elim (hj .count rfl)
      | power j=>cases j with
        | inl j=>cases j <;> first | rfl | exact False.elim (hj .word rfl)
        | inr j=>cases j <;> rfl
      | ext j=>cases j <;> rfl
      | _=>rfl
theorem copy_one (k a w N T D q:ℕ):
    ∃ t≤2*w+5,Ticks (TM2.step (machine k a)) t
      (cfg (some (.copy .one (.copy .take))) none (words (rootReady w N []) 0 D 0 (powFrame (bits w q) [] []) (UnaryFloorDiv.tok T) (bits w 0) []))
      (cfg (some .tokens) none (words (rootReady w N []) 0 D 0 (powFrame (bits w q) (bits w 1) []) (UnaryFloorDiv.tok T) (bits w 0) [])):=by
  let s:=words (rootReady w N []) 0 D 0 (powFrame (bits w q) [] []) (UnaryFloorDiv.tok T) (bits w 0) []
  obtain ⟨t,ht,h⟩:=copy_run k a .one s rfl
  have he:Function.update s (cmd .one).dst (s (cmd .one).src)=words (rootReady w N []) 0 D 0 (powFrame (bits w q) (bits w 1) []) (UnaryFloorDiv.tok T) (bits w 0) []:=by
    funext j;cases j with
    | power j=>cases j with
      | inl j=>cases j <;> rfl
      | inr j=>cases j <;> rfl
    | ext j=>cases j <;> rfl
    | _=>rfl
  rw [he] at h
  exact ⟨t,by exact ht.trans (by change 2*(bits w 1).length+5≤_;simp [bits_length]),h⟩
end SharpSparseBases.Algorithm.Binary.GridBMachine
