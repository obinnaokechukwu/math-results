module
public import SharpSparseBases.AlgorithmMachineThinSource
public import SharpSparseBases.AlgorithmMachineThinClock
import Mathlib.Tactic

/-! Complete actual source thinning from the raw original incidence wire
to the literal retained source incidence, with a finite standard machine. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

namespace ThinPair
deriving instance Fintype for Phase
end ThinPair
namespace ThinScan
deriving instance Fintype for Move
deriving instance Fintype for Phase
instance : Inhabited Phase:=⟨.request⟩

private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial

theorem finite_support:∃ S,TM1.Supports (tr machine) S := by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)]

theorem encoded_ordered_thin (order:List (Recount.Label R N Z)) (ho:∀q,q∈order)
    (inc:Fin C→List (GCell (R:=R) (N:=N) (Z:=Z))) :
    ∃ n≤polynomial (Recount.recountWire (Recount.sourceRequests order inc)).length,
      Ticks (TM2.step machine) n (input (Recount.sourceRequests order inc))
        (clean none none [] [] [] (Recount.recountWire (Recount.sourceRequests order (sourceRetained inc))) []) := by
  obtain ⟨n,hn,ht⟩:=encoded_thin (d+2) (Recount.sourceRequests order inc) (sourceRequests_width order inc)
  refine ⟨n,hn.trans (clock_polynomial _),?_⟩
  rw [outputWire_source order ho inc] at ht
  exact ht

theorem encoded_ordered_thin_one_tape (order:List (Recount.Label R N Z)) (ho:∀q,q∈order)
    (inc:Fin C→List (GCell (R:=R) (N:=N) (Z:=Z))) :
    ∃ z:TapeCfg Alphabet Phase Register,
      ∃ t≤ordinaryClock (Recount.recountWire (Recount.sourceRequests order inc)).length,
      TrCfg (clean none none [] [] [] (Recount.recountWire (Recount.sourceRequests order (sourceRetained inc))) []) z ∧
      Ticks (TM1.step (tr machine)) t
        (packedTape (Recount.recountWire (Recount.sourceRequests order inc)).length (input (Recount.sourceRequests order inc))) z := by
  obtain ⟨z,t,ht,hCfg,hRun⟩:=encoded_thin_one_tape (d+2) (Recount.sourceRequests order inc) (sourceRequests_width order inc)
  rw [outputWire_source order ho inc] at hCfg
  exact ⟨z,t,ht,hCfg,hRun⟩

end ThinScan
end SharpSparseBases.Algorithm.Binary
