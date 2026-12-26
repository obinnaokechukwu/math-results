module
public import SharpSparseBases.AlgorithmMachineGridWithinCursorGeometry
public import SharpSparseBases.AlgorithmMachineGridGeometryPrefix
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridGeometryAlias
open Turing ConditionalTM2 GridJobs

theorem within_prefix {d R N a:ℕ} {b:Fin d→ℕ}
    (x:∀j:Fin (1+2*(d+1)),Fin (blockRadix b R N 1 2 j))
    (par:GridJobIteration.Bank d 2 (1+2*(d+1))→List Bool)
    (hpar:∀i,par (cursorSlot i)=RowLookup.tokens (x i).val)
    (U:ℕ) (hU:∀i,b i≤U) (r:Reg):
    let q:=withinRankEquiv b R N x
    ∃ t≤d*(8*U+12)+2*(q.2.1.2.val+q.2.2.2.val)+8,
      Ticks (TM2.step (prefixMachine withinWhich withinWhich_inj GridWithinGeometryJoin.machine)) t
        (cfg (some (.run (.tuple (GridPairLoop.start true)))) r par withinWhich (fun _=>[]))
        (cfg none (some (geometry (a:=a) (.inr (.inl q)))) par withinWhich (fun _=>[])):=by
  dsimp only
  let q:=withinRankEquiv b R N x
  obtain ⟨t,ht,hc⟩:=GridWithinGeometryJoin.encoded_source (a:=a) q U hU r
  let child:=GridWithinGeometryJoin.owners (withinRanks q.2.1.1 q.2.2.1) q.2.1.2.val q.2.2.2.val
  have hf:∀j,match withinWhich j with | some i=>par (cursorSlot i)=child j | none=>[]=child j:=by
    intro j
    cases he:withinWhich j with
    | some i=>change par (cursorSlot i)=child j;rw [hpar];exact withinWhich_exact x j i he
    | none=>
      cases j with
      | inl j=>cases j with
        | value j=>simp [withinWhich,withinKey] at he
        | slot j=>rfl
        | scratch j=>rfl
      | inr j=>cases j with
        | x=>simp [withinWhich,withinKey] at he
        | y=>simp [withinWhich,withinKey] at he
        | sx=>rfl
        | sy=>rfl
  refine ⟨t+1,?_,?_⟩
  · change t+1≤d*(8*U+12)+2*(q.2.1.2.val+q.2.2.2.val)+8
    omega
  · apply prefix_encoded (d:=d) (J:=2) (M:=1+2*(d+1)) (G:=GridWithinGeometryJoin.Bank d) (P:=GridWithinGeometryJoin.Phase d) withinWhich withinWhich_inj GridWithinGeometryJoin.machine
      (.tuple (GridPairLoop.start true)) r (geometry (a:=a) (.inr (.inl q))) t par (fun _=>[]) child
    · intro j
      have h:=hf j
      cases he:withinWhich j <;> rw [he] at h
      all_goals exact h
    · exact hc

end SharpSparseBases.Algorithm.Binary.GridGeometryAlias
