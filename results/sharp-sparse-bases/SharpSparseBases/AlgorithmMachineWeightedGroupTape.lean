module
public import SharpSparseBases.AlgorithmMachineWeightedGroupSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedGroup
open Turing Turing.TM2to1 StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
noncomputable section
namespace Bank
deriving instance Fintype for WeightedGroup.Bank
end Bank
namespace Phase
deriving instance Fintype for WeightedGroup.Phase
end Phase
instance {d a:ℕ}:Inhabited (Phase d a):=⟨.done⟩
theorem stack_calls (d a:ℕ) (ha:0<a) (p:Phase d a):stackCalls (machine d a ha p)≤6:=by
  cases p with
  | grid p=>rw [machine,relocate_calls];exact (GridChosenProvision.stack_calls d a ha p).trans (by decide)
  | middle p=>rw [machine,relocate_calls];exact (GridMiddleMaskLoop.stack_calls p).trans (by decide)
  | guard p=>rw [machine,relocate_calls];exact (WordNonzero.stack_calls p).trans (by decide)
  | threshold p=>rw [machine,relocate_calls];exact WeightedThresholdMaster.stack_calls p
  | _=>simp [machine,stackCalls]

private theorem stmt_support {d a:ℕ} (q:Stmt d a):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (d a:ℕ) (ha:0<a):∃ S,TM1.Supports (tr (machine d a ha)) S:=by
  have h:TM2.Supports (machine d a ha) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩

def inputP (d U w W A:ℕ):ℕ:=GridChosenProvision.initialP d U w W+WeightedThresholdMaster.inputP W 0 A

theorem initial_bound {d a:ℕ} (s:GridChosenProvision.Bank d a→List Bool) (C r mult U w W:ℕ) (out:List Bool)
    (hs:Bounded s (GridChosenProvision.initialP d U w W)) (hC:C≤W) (hr:r≤W) (hg:mult≤W):
    Bounded (input s C r mult out).stk (inputP d U w W out.length):=by
  have h:=WeightedThresholdMaster.input_bound W 0 C 0 r mult [] [] [] [] out
    (Nat.zero_le _) hC (Nat.zero_le _) hr hg (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  intro j
  cases j with
  | grid j=>exact (hs j).trans (Nat.le_add_right _ _)
  | threshold j=>exact (h j).trans (Nat.le_add_left _ _)
  | _=>exact Nat.zero_le _

theorem ordinary_run {d a:ℕ} (ha:0<a) (x y:Cfg d a) (n L T:ℕ)
    (h:Ticks (TM2.step (machine d a ha)) n x y) (hn:n≤T) (hL:Bounded x.stk L):
    ∃ z:TapeCfg Alphabet (Phase d a) (Option Bool),∃ t≤SingletonTape.ordinaryClock L T 6,
      TrCfg y z∧Ticks (TM1.step (tr (machine d a ha))) t (packedTape L x) z:=by
  exact SingletonTape.translated _ _ _ _ _ _ _ hL hn (stack_calls d a ha) h

theorem threshold_clock_mono (W M M':ℕ) (h:M≤M'):
    WeightedThresholdMaster.clockP W M≤WeightedThresholdMaster.clockP W M':=by
  exact WeightedThresholdMaster.clock_bound W W W W W M M' le_rfl le_rfl le_rfl le_rfl h

open SharpSparseBases.Algorithm WeightedGreedy GridJobs GridChosenSource
variable {d a R N C:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
omit [∀i,Fintype (Z i)] in
theorem middle_length_bound (rz:∀i,Z i≃Fin (z i)) (g:GridDraw Z b) (W:ℕ) (hz:∀i,z i≤W):
    (GreedyBox.middleMask (fun i=>List.ofFn (rz i).symm) (fun i=>Finset.univ.image (g i))).length≤d*W:=by
  simp only [GreedyBox.middleMask,List.length_flatten,List.map_ofFn,Function.comp_def,List.length_ofFn,List.sum_ofFn]
  apply le_trans (Finset.sum_le_sum (fun i _=>hz i))
  simp

set_option maxHeartbeats 1000000 in
omit [∀i,Fintype (Z i)] in
theorem raw_input_bound (Lims:GridCandidateMaster.Limits b z R N a) (rz:∀i,Z i≃Fin (z i))
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (T W r mult:ℕ) (out:List Bool)
    (hC:C≤W) (hT:T≤W) (hr:r≤W) (hm:mult≤W)
    (hw:(Recount.recountWire (rawRequests rz incidence)).length≤W):
    Bounded (input (rawGrid Lims rz F incidence T) C r mult out).stk (inputP d Lims.U Lims.w W out.length):=by
  have hs':Bounded ((GridPrep.cfg (d:=d) (a:=a) none none (GridPrep.rawFrame b z R N Lims.w Lims.B Lims.RT
      (LocalDense.table (classPredicate rz F) (List.ofFn (sizes rz (R:=R) (N:=N)))))).stk) (GridPrep.initialP d Lims.U Lims.w):=by
    have hd:=GridJobIteration.source_data_bound F rz Lims.U Lims.hsize Lims.hR Lims.hN
    rw [GridChosenProvision.size_rad rz]
    exact GridPrep.raw_initial_bound b z R N Lims.w Lims.B Lims.RT Lims.U _ Lims.hR Lims.hN Lims.hslots Lims.hsize hd
  have hs:Bounded (rawGrid Lims rz F incidence T) (GridChosenProvision.initialP d Lims.U Lims.w W):=
    GridChosenProvision.initial_bound _ C T Lims.U Lims.w W _ hs' hC hT hw
  exact initial_bound _ C r mult Lims.U Lims.w W out hs hC hr hm

end
end SharpSparseBases.Algorithm.Binary.WeightedGroup
