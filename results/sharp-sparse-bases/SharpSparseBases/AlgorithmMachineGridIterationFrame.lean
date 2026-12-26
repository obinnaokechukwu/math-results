module
public import SharpSparseBases.AlgorithmMachineGridJobIteration
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobIteration
open GridDynamicOwners GridOnline

def inputFrame {d J M:ℕ} (w B RT:ℕ) (s:State) (rad:Fin (K d)→ℕ) (data:List Bool)
    (support:Fin d→List ℕ) (src:Fin M→ℕ):GridJobScoreJoin.Bank d J M→List Bool:=
  GridJobScoreJoin.separate
    (GridRankRouteJoin.owners (combined (fun _=>0) (fun _=>0) (fun _=>0) (fun _=>0) rad data w support []) src)
    (GridScaleOnlineJoin.separate (GridAtomScale.initial w 0 0 B RT)
      (GridOnlineStep.inputWords w s ⟨true,0,1⟩))
def outputFrame {d J M:ℕ} (w B RT:ℕ) (s:State) (q:Atom) (rad:Fin (K d)→ℕ) (data:List Bool)
    (support:Fin d→List ℕ) (src:Fin M→ℕ) (slots:Fin (L d J)→ℕ) (c:Fin (C d J)→ℕ)
    (state:LocalOdometer.State (L d J)) (n den:ℕ):GridJobScoreJoin.Bank d J M→List Bool:=
  GridJobScoreJoin.separate
    (GridJobScoreJoin.retireCount (GridRankRouteJoin.owners (GridDynamicOwners.owners
      (GridOccurrenceBinary.owners (J:=J) state slots c rad data 0 0 w n den) support []) src))
    (GridScaleOnlineJoin.separate (GridScaleOnlineJoin.clearedScale w B RT)
      (GridOnlineRetire.retireWords (GridOnlineStep.outputWords w s q)))

theorem input_alias_values {d J M:ℕ} (a:RouteBank d J M→List Bool) (w n den B RT:ℕ) (s:State) (q:Atom):
    GridJobScoreJoin.separate a (GridScaleOnlineJoin.separate (GridAtomScale.initial w n den B RT)
      (GridOnlineStep.inputWords w s q))=
      GridJobScoreJoin.separate a (GridScaleOnlineJoin.separate (GridAtomScale.initial w 0 0 B RT)
      (GridOnlineStep.inputWords w s ⟨true,0,1⟩)):=by
  funext k
  cases k with
  | inl k=>rfl
  | inr k=>cases k with
    | inl k=>cases k with
      | inl j=>cases j <;> rfl
      | inr j=>cases j <;> rfl
    | inr k=>cases k with
      | inl j=>cases j <;> rfl
      | inr j=>rfl

theorem input_lo {d J M:ℕ} (w B RT:ℕ) (s:State) (rad:Fin (K d)→ℕ) (data:List Bool)
    (support:Fin d→List ℕ) (src:Fin M→ℕ) (i:Fin M):
    inputFrame (J:=J) w B RT s rad data support src (.inl (.inr (.inl i)))=RowLookup.tokens (src i):=rfl
theorem output_zero {d J M:ℕ} (w B RT:ℕ) (s:State) (q:Atom) (rad:Fin (K d)→ℕ) (data:List Bool)
    (support:Fin d→List ℕ) (src:Fin M→ℕ) (slots:Fin (L d J)→ℕ) (c:Fin (C d J)→ℕ)
    (state:LocalOdometer.State (L d J)) (n den:ℕ):
    outputFrame w B RT s q rad data support src slots c state n den zeroBank=bits w 0:=rfl

theorem rearm_route {d J M:ℕ} (w B RT:ℕ) (s:State) (q:Atom) (rad:Fin (K d)→ℕ) (data:List Bool)
    (support:Fin d→List ℕ) (src:Fin M→ℕ) (slots:Fin (L d J)→ℕ) (c:Fin (C d J)→ℕ)
    (state:LocalOdometer.State (L d J)) (n den:ℕ) (k:RouteBank d J M):
    rearmOut (outputFrame w B RT s q rad data support src slots c state n den) (.inl k)=
      inputFrame (J:=J) w B RT (step s q) rad data support src (.inl k):=by
  change GridJobRearm.initCount (GridJobRearm.cleared (GridJobScoreJoin.retireCount _)) (bits w 0) k=_
  rw [GridJobRearm.canonical_rearm];rfl

theorem flip_ledger {d J M:ℕ} (w B RT:ℕ) (s:State) (q:Atom) (rad:Fin (K d)→ℕ) (data:List Bool)
    (support:Fin d→List ℕ) (src dst:Fin M→ℕ) (slots:Fin (L d J)→ℕ) (c:Fin (C d J)→ℕ)
    (state:LocalOdometer.State (L d J)) (n den:ℕ):
    toggle (setLo (rearmOut (outputFrame w B RT s q rad data support src slots c state n den))
      (fun i=>RowLookup.tokens (dst i)))=inputFrame (J:=J) w B RT (step s q) rad data support dst:=by
  funext k
  cases k with
  | inl k=>cases k with
    | inl k=>change rearmOut (outputFrame w B RT s q rad data support src slots c state n den) (.inl (.inl k))=_
             rw [rearm_route];rfl
    | inr k=>cases k with
      | inl i=>rfl
      | inr i=>cases i;change rearmOut (outputFrame w B RT s q rad data support src slots c state n den) (.inl (.inr (.inr ())))=_
               rw [rearm_route];rfl
  | inr k=>cases k with
    | inl k=>cases k with
      | inl j=>cases j <;> rfl
      | inr j=>cases j <;> rfl
    | inr k=>cases k with
      | inl j=>cases j <;> rfl
      | inr j=>rfl

end SharpSparseBases.Algorithm.Binary.GridJobIteration
