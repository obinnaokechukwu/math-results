module
public import SharpSparseBases.AlgorithmMachineGridSelectRank
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSelectRank
open Turing ConditionalTM2 GridJobs GridOnline
universe u
variable {d a:ℕ} {b:Fin d→ℕ} {Z:Fin d→Type u} {X Y:Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [∀i,DecidableEq (Z i)]
theorem encoded_source_choose (F:Finset (GridCell X Y Z)) (S T:GridSupports Z b)
    (baseS:SupportAssignment S) (baseT:SupportAssignment T) (h:∀s,(S s).card=(T s).card) (B RT:ℕ)
    (qs:List (Job X Y b a)) (hqs:qs.Perm ((Finset.univ:Finset (Job X Y b a)).toList))
    (w cur best:ℕ)
    (h₁:((qs.map (rawAtom F S baseS B RT)).foldl step zero).pos+
        ((qs.map (rawAtom F T baseT B RT)).foldl step zero).neg<2^w)
    (h₂:((qs.map (rawAtom F T baseT B RT)).foldl step zero).pos+
        ((qs.map (rawAtom F S baseS B RT)).foldl step zero).neg<2^w):
    let s:=(qs.map (rawAtom F S baseS B RT)).foldl step zero
    let t:=(qs.map (rawAtom F T baseT B RT)).foldl step zero
    let keep:=decide (gridEvaluate F S baseS a B RT≤gridEvaluate F T baseT a B RT)
    ∃ n≤38*w+2*cur+best+50,Ticks (TM2.step machine) n
      (input w s.pos s.neg t.pos t.neg cur best)
      (cfg none (some keep) (CrossSumChoose.terminalOwners w s.pos s.neg t.pos t.neg keep)
        (RowLookup.tokens cur) (RowLookup.tokens (if keep then best else cur))):=by
  dsimp only
  let s:=(qs.map (rawAtom F S baseS B RT)).foldl step zero
  let t:=(qs.map (rawAtom F T baseT B RT)).foldl step zero
  obtain ⟨n,hn,hc⟩:=encoded w s.pos s.neg t.pos t.neg cur best h₁ h₂
  have e:decide (s.pos+t.neg≤t.pos+s.neg)=decide (gridEvaluate F S baseS a B RT≤gridEvaluate F T baseT a B RT):=by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact (raw_fold_compare F S T baseS baseT h B RT qs hqs).symm
  rw [e] at hc
  exact ⟨n,hn,hc⟩
end SharpSparseBases.Algorithm.Binary.GridSelectRank
