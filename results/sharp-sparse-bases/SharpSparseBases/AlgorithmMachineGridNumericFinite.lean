module
public import SharpSparseBases.AlgorithmMachineGridNumericComplete
public import SharpSparseBases.AlgorithmMachineRawGlobalTape
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
noncomputable section
namespace GridNumericFiniteInstances
deriving instance Fintype for ParameterFloorProduct.Phase
deriving instance Fintype for SampleT0.Phase
deriving instance Fintype for SampleT0Caps.Phase
deriving instance Fintype for GridNumericGuard.Phase
instance {d:ℕ}:Inhabited (GridNumericGuard.Phase d):=⟨.done false⟩
end GridNumericFiniteInstances
namespace GridNumericGuard
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler StackLinker
open CountedTapeShuttle (TapeCfg)
def calls (d:ℕ):ℕ:=GridBMachine.calls (4*(d+2)) (GridPrep.sampleA d)
theorem stack_calls {d:ℕ} (p:Phase d):stackCalls (machine p)≤calls d:=by
  cases p with
  | caps q=>rw [machine,relocate_calls];exact (SampleT0Caps.stack_calls q).trans (by unfold calls GridBMachine.calls;omega)
  | guard=>simp [machine,stackCalls,calls,GridBMachine.calls]
  | B q=>rw [machine,relocate_calls];exact GridBMachine.stack_calls _ _ q
  | RT q=>rw [machine,relocate_calls];exact (GridRT.stack_calls q).trans (by unfold calls GridBMachine.calls;omega)
  | done ok=>simp [machine,stackCalls]
private theorem stmt_support {d:ℕ} (q:Stmt d):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (d:ℕ):∃ S,TM1.Supports (tr (machine (d:=d))) S:=by
  have h:TM2.Supports (machine (d:=d)) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
def tapeClock (d L T:ℕ):ℕ:=T*(1+calls d*(2*(L+T*calls d)+3))
theorem ordinary_run {d:ℕ} (x y:Cfg d) (n L T:ℕ)
    (h:Ticks (TM2.step machine) n x y) (hn:n≤T) (hL:Bounded x.stk L):
    ∃ z:TapeCfg Alphabet (Phase d) Reg,∃ t≤tapeClock d L T,TrCfg y z ∧
      Ticks (TM1.step (tr machine)) t (packedTape L x) z:=by
  obtain ⟨z,t,ht,hcfg,htrace⟩:=translate_run machine h (packedTape_related _ _ hL) _ (calls d) hL stack_calls
  refine ⟨z,t,ht.trans ?_,hcfg,htrace⟩;unfold tapeClock;gcongr
theorem initial_bound {d:ℕ} (w globalN R r A v:ℕ) (b:Fin d→ℕ) (U:ℕ)
    (hU:∀i,ParameterFloorProduct.sourceNumerator r b i≤U) (hV:∀i,ParameterFloorProduct.sourceDenominator A v i≤U):
    Bounded (initial w globalN R r A v b).stk (w+R+U):=by
  have hw:w≤w+R+U:=by omega
  have hR:R≤w+R+U:=by omega
  have hV':U≤w+R+U:=by omega
  intro j;cases j with
  | N=>change (bits w globalN).length≤_;simpa only [bits_length] using hw
  | zero=>change (bits w 0).length≤_;simpa only [bits_length] using hw
  | one=>change (bits w 1).length≤_;simpa only [bits_length] using hw
  | R=>change (List.replicate R false).length≤_;simpa using hR
  | B j=>change (if (bKey (d:=d) j).isSome then [] else []).length≤_;split <;> exact Nat.zero_le _
  | RT j=>change (if (rtKey (d:=d) j).isSome then [] else []).length≤_;split <;> exact Nat.zero_le _
  | caps j=>cases j with
    | src j=>cases j with
      | r=>change (List.replicate r false).length≤_;have h:=hU 0;change r≤U at h;simpa using h.trans hV'
      | b i=>change (List.replicate (b i) false).length≤_;have h:=hU i.succ;change b i≤U at h;simpa using h.trans hV'
      | g=>change (List.replicate (2^v) true).length≤_;have h:=hV 0;change 2^v≤U at h;simpa using h.trans hV'
      | A=>change (List.replicate A true).length≤_;have h:=hV 2;change A≤U at h;simpa using h.trans hV'
      | v=>change (List.replicate v true).length≤_;have h:=hV 3;change v+1≤U at h;simp;omega
      | thirtytwo=>exact Nat.zero_le _
    | _=>exact Nat.zero_le _
end GridNumericGuard
end
end SharpSparseBases.Algorithm.Binary
