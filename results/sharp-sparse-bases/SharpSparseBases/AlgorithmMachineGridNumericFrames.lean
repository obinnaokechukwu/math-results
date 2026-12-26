module
public import SharpSparseBases.AlgorithmMachineGridNumericGuard
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridNumericGuard
open Turing ConditionalTM2 StackLinker
theorem b_project {d:ℕ} (z:SampleT0Caps.Bank d→List Bool) (N R zero one:List Bool)
    (bs:GridBMachine.Bank→List Bool) (rs:GridRT.Bank→List Bool)
    (hN:bs bkN=N) (hOne:bs bkOne=one) (hZero:bs bkZero=zero) (hT:bs bkT=z (.child .T)):
    project (bLayout d) (frame z N R zero one bs rs)=bs:=by
  funext j
  change (frame z N R zero one bs rs (bSlot j)).map id=bs j
  rw [List.map_id];simp only [bSlot,bKey]
  split_ifs with hn ho hz ht
  · subst j;exact hN.symm
  · subst j;exact hOne.symm
  · subst j;exact hZero.symm
  · subst j;exact hT.symm
  · simp [frame,bKey,hn,ho,hz,ht]
theorem rt_project {d:ℕ} (z:SampleT0Caps.Bank d→List Bool) (N R zero one:List Bool)
    (bs:GridBMachine.Bank→List Bool) (rs:GridRT.Bank→List Bool)
    (hR:rs .R=R) (hZero:rs .zero=zero) (hT:rs .T=z (.child .T)):
    project (rtLayout d) (frame z N R zero one bs rs)=rs:=by
  funext j
  change (frame z N R zero one bs rs (rtSlot j)).map id=rs j
  rw [List.map_id];cases j <;> simp_all [frame,rtSlot,rtKey,total]
theorem b_blank_other {d:ℕ} (w N T:ℕ) (j:GridBMachine.Bank)
    (h:bKey (d:=d) j=none):GridInitCommand.owners (GridBMachine.start w N T) j=[]:=by
  have hn:j≠bkN:=by intro e;subst j;contradiction
  have ho:j≠bkOne:=by intro e;subst j;contradiction
  have hz:j≠bkZero:=by intro e;subst j;contradiction
  have ht:j≠bkT:=by intro e;subst j;contradiction
  cases j with
  | inr j=>rfl
  | inl j=>cases j with
    | ext j=>cases j <;> first | rfl | exact False.elim (hz rfl) | exact False.elim (ht rfl)
    | div j=>cases j <;> rfl
    | power j=>cases j with
      | inl j=>cases j <;> rfl
      | inr j=>cases j <;> rfl
    | root j=>cases j with
      | inr j=>rfl
      | inl j=>cases j with
        | inr j=>cases j <;> first | rfl | exact False.elim (hn rfl) | exact False.elim (ho rfl)
        | inl j=>cases j with
          | inl j=>cases j <;> rfl
          | inr j=>cases j <;> rfl
theorem b_blank_frame {d:ℕ} (z:SampleT0Caps.Bank d→List Bool) (w N T:ℕ) (R zero one:List Bool)
    (rs:GridRT.Bank→List Bool):
    frame z (bits w N) R zero one (fun _=>[]) rs=
      frame z (bits w N) R zero one (GridInitCommand.owners (GridBMachine.start w N T)) rs:=by
  funext j;cases j with
  | B j=>by_cases h:(bKey (d:=d) j).isSome
         · simp [frame,h]
         · have e:bKey (d:=d) j=none:=by cases e:bKey (d:=d) j <;> simp_all
           simp [frame,h,b_blank_other w N T j e]
  | _=>rfl
theorem rt_blank_other {d:ℕ} (w R T:ℕ) (j:GridRT.Bank) (h:rtKey (d:=d) j=none):
    (GridRT.input w R T).stk j=[]:=by
  cases j with
  | R=>cases h
  | T=>cases h
  | zero=>cases h
  | power j=>cases j with
    | inl j=>cases j <;> rfl
    | inr j=>cases j <;> rfl
  | _=>rfl
theorem rt_blank_frame {d:ℕ} (z:SampleT0Caps.Bank d→List Bool) (w R T:ℕ) (N zero one:List Bool)
    (bs:GridBMachine.Bank→List Bool):
    frame z N (List.replicate R false) zero one bs (fun _=>[])=
      frame z N (List.replicate R false) zero one bs (GridRT.input w R T).stk:=by
  funext j;cases j with
  | RT j=>by_cases h:(rtKey (d:=d) j).isSome
          · simp [frame,h]
          · have e:rtKey (d:=d) j=none:=by cases e:rtKey (d:=d) j <;> simp_all
            simp [frame,h,rt_blank_other w R T j e]
  | _=>rfl
theorem b_frame_outside {d:ℕ} (z:SampleT0Caps.Bank d→List Bool) (N R zero one:List Bool)
    (bs cs:GridBMachine.Bank→List Bool) (rs:GridRT.Bank→List Bool) (j:Bank d)
    (h:∀ i,j≠(bLayout d).slot i):
    frame z N R zero one cs rs j=frame z N R zero one bs rs j:=by
  cases j with
  | B j=>cases e:bKey (d:=d) j with
    | none=>exact False.elim (h j (by simp [bLayout,bSlot,e]))
    | some k=>simp [frame,e]
  | _=>rfl
theorem rt_frame_outside {d:ℕ} (z:SampleT0Caps.Bank d→List Bool) (N R zero one:List Bool)
    (bs:GridBMachine.Bank→List Bool) (rs ts:GridRT.Bank→List Bool) (j:Bank d)
    (h:∀ i,j≠(rtLayout d).slot i):
    frame z N R zero one bs ts j=frame z N R zero one bs rs j:=by
  cases j with
  | RT j=>cases e:rtKey (d:=d) j with
    | none=>exact False.elim (h j (by simp [rtLayout,rtSlot,e]))
    | some k=>simp [frame,e]
  | _=>rfl
end SharpSparseBases.Algorithm.Binary.GridNumericGuard
