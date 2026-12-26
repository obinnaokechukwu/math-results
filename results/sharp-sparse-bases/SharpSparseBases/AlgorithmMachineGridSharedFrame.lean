module
public import SharpSparseBases.AlgorithmMachineGridSharedTransfer
public import SharpSparseBases.AlgorithmMachineGridIterationSource
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSharedScore
open Turing ConditionalTM2 GridDynamicOwners GridOnline
def sharedWords {d:ℕ} (w B RT:ℕ) (s:State) (rad:Fin (K d)→ℕ)
    (data:List Bool) (support:Fin d→List ℕ) (p:Bool):Shared d→List Bool
  | .radix i=>RowLookup.tokens (rad i)
  | .support i=>UnaryRecordLookup.wire (support i)
  | .data=>data
  | .B=>bits w B
  | .RT=>bits w RT
  | .zero=>bits w 0
  | .one=>bits w 1
  | .ledger b c=>if b=p then
      match c with | .den=>bits w s.den | .pos=>bits w s.pos | .neg=>bits w s.neg
    else []
theorem owners_home {d J M:ℕ} (w B RT:ℕ) (s:State) (rad:Fin (K d)→ℕ)
    (data:List Bool) (support:Fin d→List ℕ) (src:Fin M→ℕ) (high:Fin M→List Bool)
    (p b:Bool) (j:Shared d):
    GridJobIteration.owners p (GridJobIteration.inputFrame (J:=J) w B RT s rad data support src) high (home b j)
      =sharedWords w B RT s rad data support (b ^^ p) j:=by
  cases b <;> cases p <;> cases j <;> try rfl
  all_goals rename_i j c;cases j <;> cases c <;> rfl
theorem cycle_home {d J M:ℕ} (w B RT:ℕ) (s:State) (rad:Fin (K d)→ℕ)
    (data:List Bool) (support:Fin d→List ℕ) (r:Fin M→ℕ) (i:ℕ) (p b:Bool) (j:Shared d):
    GridJobIteration.owners p (GridJobIteration.cycleOwners (J:=J) w B RT s rad data support r i)
      (LocalOdometer.iterate (LocalOdometer.initialState r) i).2 (home b j)
      =sharedWords w B RT s rad data support (b ^^ p) j:=
  owners_home w B RT s rad data support _ _ p b j
end SharpSparseBases.Algorithm.Binary.GridSharedScore
