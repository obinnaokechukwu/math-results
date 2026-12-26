module
public import SharpSparseBases.AlgorithmMachineGridGeometryAlias
public import SharpSparseBases.AlgorithmMachineGridCursorJobs
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridGeometryAlias
open GridJobs

def withinKey {d:ℕ}:GridWithinGeometryJoin.Bank d→Option (Fin 2×Fin (d+1))
  | .inl (.value k)=>
    let z:Fin d×Fin 2:=finProdFinEquiv.symm k
    some (z.2,z.1.castSucc)
  | .inr .x=>some (0,Fin.last d)
  | .inr .y=>some (1,Fin.last d)
  | _=>none
def withinWhich {d:ℕ} (j:GridWithinGeometryJoin.Bank d):Option (Fin (1+2*(d+1))):=
  (withinKey j).map (fun z=>Fin.natAdd 1 (finProdFinEquiv z))
def withinInverse {d:ℕ} (k:Fin 2×Fin (d+1)):GridWithinGeometryJoin.Bank d:=
  Fin.lastCases (if k.1=0 then .inr .x else .inr .y)
    (fun j=>.inl (.value (finProdFinEquiv (j,k.1)))) k.2
theorem withinKey_inverse {d:ℕ} (j:GridWithinGeometryJoin.Bank d) (k:Fin 2×Fin (d+1))
    (h:withinKey j=some k):withinInverse k=j:=by
  cases j with
  | inl j=>cases j with
    | slot j=>simp [withinKey] at h
    | scratch j=>simp [withinKey] at h
    | value j=>
      have e:k=((finProdFinEquiv.symm j).2,(finProdFinEquiv.symm j).1.castSucc):= (Option.some.inj h).symm
      rw [e]
      unfold withinInverse
      rw [Fin.lastCases_castSucc]
      exact congrArg (fun k=>Sum.inl (GridPairLoop.Bank.value k)) (Equiv.apply_symm_apply _ _)
  | inr j=>cases j with
    | x=>have e:k=(0,Fin.last d):=(Option.some.inj h).symm;rw [e];simp [withinInverse]
    | y=>have e:k=(1,Fin.last d):=(Option.some.inj h).symm;rw [e];simp [withinInverse]
    | sx=>simp [withinKey] at h
    | sy=>simp [withinKey] at h
theorem withinKey_inj {d:ℕ} (i j:GridWithinGeometryJoin.Bank d) (k:Fin 2×Fin (d+1))
    (hi:withinKey i=some k) (hj:withinKey j=some k):i=j:=
  (withinKey_inverse i k hi).symm.trans (withinKey_inverse j k hj)
theorem withinWhich_inj {d:ℕ} (i j:GridWithinGeometryJoin.Bank d) (k:Fin (1+2*(d+1)))
    (hi:withinWhich i=some k) (hj:withinWhich j=some k):i=j:=by
  cases hki:withinKey i with
  | none=>simp [withinWhich,hki] at hi
  | some x=>cases hkj:withinKey j with
    | none=>simp [withinWhich,hkj] at hj
    | some y=>
      have he:some (Fin.natAdd 1 (finProdFinEquiv x))=some (Fin.natAdd 1 (finProdFinEquiv y)):=by
        simpa [withinWhich,hki,hkj] using hi.trans hj.symm
      have he:=Option.some.inj he
      have hv:=congrArg Fin.val he
      have hf:finProdFinEquiv x=finProdFinEquiv y:=by
        apply Fin.ext
        change 1+(finProdFinEquiv x).val=1+(finProdFinEquiv y).val at hv
        omega
      have hxy:=finProdFinEquiv.injective hf
      subst y
      exact withinKey_inj i j x hki hkj

theorem withinWhich_exact {d R N:ℕ} {b:Fin d→ℕ}
    (x:∀j:Fin (1+2*(d+1)),Fin (blockRadix b R N 1 2 j))
    (j:GridWithinGeometryJoin.Bank d) (i:Fin (1+2*(d+1))) (h:withinWhich j=some i):
    let q:=withinRankEquiv b R N x
    RowLookup.tokens (x i).val=GridWithinGeometryJoin.owners (withinRanks q.2.1.1 q.2.2.1) q.2.1.2.val q.2.2.2.val j:=by
  dsimp only
  let q:=withinRankEquiv b R N x
  cases j with
  | inl j=>cases j with
    | slot j=>simp [withinWhich,withinKey] at h
    | scratch j=>simp [withinWhich,withinKey] at h
    | value j=>
      let z:Fin d×Fin 2:=finProdFinEquiv.symm j
      have hi:i=withinRoute d (finProdFinEquiv (z.2,z.1.castSucc.succ)):=by
        simp [withinWhich,withinKey,z,withinRoute,Equiv.symm_apply_apply] at h ⊢
        exact h.symm
      rw [hi,withinRoute_exact (a:=0) x]
      change RowLookup.tokens (cellRank (a:=0) (.inr (.inl q)) (finProdFinEquiv (z.2,z.1.castSucc.succ)))=_
      unfold cellRank
      rw [Equiv.symm_apply_apply,Fin.cases_succ,Fin.lastCases_castSucc]
      change RowLookup.tokens ((cells (a:=0) (.inr (.inl q)) z.2).2.1 z.1).val=RowLookup.tokens (withinRanks q.2.1.1 q.2.2.1 j)
      unfold withinRanks
      change RowLookup.tokens ((cells (a:=0) (.inr (.inl q)) z.2).2.1 z.1).val=RowLookup.tokens (if z.2=0 then (q.2.1.1 z.1).val else (q.2.2.1 z.1).val)
      by_cases hz:z.2=0
      · rw [hz];rfl
      · have hz1:z.2=1:=Fin.ext (by have h:=z.2.isLt;have h0:z.2.val≠0:=fun h=>hz (Fin.ext h);omega)
        rw [hz1];rfl
  | inr j=>cases j with
    | sx=>simp [withinWhich,withinKey] at h
    | sy=>simp [withinWhich,withinKey] at h
    | x=>
      have hi:i=withinRoute d (finProdFinEquiv (0,(Fin.last d).succ)):=by
        simp [withinWhich,withinKey,withinRoute,Equiv.symm_apply_apply] at h ⊢;exact h.symm
      rw [hi,withinRoute_exact (a:=0) x]
      unfold cellRank
      rw [Equiv.symm_apply_apply,Fin.cases_succ,Fin.lastCases_last]
      rfl
    | y=>
      have hi:i=withinRoute d (finProdFinEquiv (1,(Fin.last d).succ)):=by
        simp [withinWhich,withinKey,withinRoute,Equiv.symm_apply_apply] at h ⊢;exact h.symm
      rw [hi,withinRoute_exact (a:=0) x]
      unfold cellRank
      rw [Equiv.symm_apply_apply,Fin.cases_succ,Fin.lastCases_last]
      rfl
end SharpSparseBases.Algorithm.Binary.GridGeometryAlias
