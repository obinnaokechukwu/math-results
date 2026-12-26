module
public import SharpSparseBases.AlgorithmMachineGridPairLoop
public import SharpSparseBases.AlgorithmMachineLocalGridJobs
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobs
universe u
variable {d:ℕ} {b:Fin d→ℕ}

def withinPair (i:Fin d):GridPairLoop.Pair (d*2):=
  ⟨(finProdFinEquiv (i,0),finProdFinEquiv (i,1)),by
    intro h
    have hh:=congrArg Prod.snd (finProdFinEquiv.injective h)
    exact (by decide : (0:Fin 2)≠1) hh⟩

def withinRanks (p q:GridIndex b):Fin (d*2)→ℕ:=
  fun j=>let z:Fin d×Fin 2:=finProdFinEquiv.symm j
    if z.2=0 then (p z.1).val else (q z.1).val

theorem withinRanks_zero (p q:GridIndex b) (i:Fin d):
    withinRanks p q (finProdFinEquiv (i,(0:Fin 2)))=(p i).val:=by
  unfold withinRanks
  rw [Equiv.symm_apply_apply]
  rfl
theorem withinRanks_one (p q:GridIndex b) (i:Fin d):
    withinRanks p q (finProdFinEquiv (i,(1:Fin 2)))=(q i).val:=by
  unfold withinRanks
  rw [Equiv.symm_apply_apply]
  rfl

theorem within_tuple_eq (p q:GridIndex b):
    GridPairLoop.all withinPair (fun _=>0) (withinRanks p q)=true ↔ p=q :=by
  rw [GridPairLoop.all_true]
  constructor
  · intro h
    funext i
    apply Fin.ext
    have hh:=h i rfl
    change withinRanks p q (finProdFinEquiv (i,0))=withinRanks p q (finProdFinEquiv (i,1)) at hh
    rwa [withinRanks_zero,withinRanks_one] at hh
  · rintro rfl i _
    change withinRanks p p (finProdFinEquiv (i,0))=withinRanks p p (finProdFinEquiv (i,1))
    rw [withinRanks_zero,withinRanks_one]

theorem encoded_within_tuple_eq (p q:GridIndex b) (U:ℕ) (hU:∀i,b i≤U) (r:GridPairLoop.Reg):
    ∃ t≤d*(8*U+12)+1,
      ConditionalTM2.Ticks (Turing.TM2.step (GridPairLoop.machine withinPair)) t
        (GridPairLoop.cfg (some (GridPairLoop.start true)) r (fun _=>0) (withinRanks p q))
        (GridPairLoop.cfg none (some (decide (p=q))) (fun _=>0) (withinRanks p q)):=by
  have hvals (j:Fin (d*2)):withinRanks p q j≤U:=by
    unfold withinRanks;dsimp only;split <;> exact (Fin.isLt _).le.trans (hU _)
  obtain ⟨t,ht,h⟩:=GridPairLoop.encoded withinPair (fun _=>0) (withinRanks p q) U (fun _=>Nat.zero_le _) hvals r
  have he:GridPairLoop.all withinPair (fun _=>0) (withinRanks p q)=decide (p=q):=
    Bool.eq_iff_iff.mpr ((within_tuple_eq p q).trans (decide_eq_true_iff : decide (p=q)=true ↔ p=q).symm)
  rw [he] at h
  exact ⟨t,ht,h⟩

end SharpSparseBases.Algorithm.Binary.GridJobs
