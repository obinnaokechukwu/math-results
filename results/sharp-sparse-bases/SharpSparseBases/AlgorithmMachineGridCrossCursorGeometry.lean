module
public import SharpSparseBases.AlgorithmMachineGridDistinctLoop
public import SharpSparseBases.AlgorithmMachineGridGeometryPrefix
public import SharpSparseBases.AlgorithmMachineGridCursorJobs
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridGeometryAlias
open Turing ConditionalTM2 GridJobs GridLocalPlan

def crossWhich {d a:ℕ} (axis:Fin d):GridDistinctLoop.Bank (a*2)→Option (Fin (2+a*(d+(d+1))))
  | .value j=>
    let z:Fin a×Fin 2:=finProdFinEquiv.symm j
    some (Fin.natAdd 2 (finProdFinEquiv (z.1,
                  if z.2=0 then Fin.castAdd (d+1) axis else Fin.natAdd d axis.castSucc)))
  | .scratch _=>none

theorem crossWhich_inj {d a:ℕ} (axis:Fin d) (i j:GridDistinctLoop.Bank (a*2)) (k:Fin (2+a*(d+(d+1))))
    (hi:crossWhich axis i=some k) (hj:crossWhich axis j=some k):i=j:=by
  cases i with
  | scratch i=>simp [crossWhich] at hi
  | value i=>cases j with
    | scratch j=>simp [crossWhich] at hj
    | value j=>
      let x:Fin a×Fin 2:=finProdFinEquiv.symm i
      let y:Fin a×Fin 2:=finProdFinEquiv.symm j
      let A:=fun z:Fin 2=>if z=0 then Fin.castAdd (d+1) axis else Fin.natAdd d axis.castSucc
      have he:Fin.natAdd 2 (finProdFinEquiv (x.1,A x.2))=Fin.natAdd 2 (finProdFinEquiv (y.1,A y.2)):=
        Option.some.inj (hi.trans hj.symm)
      have he':finProdFinEquiv (x.1,A x.2)=finProdFinEquiv (y.1,A y.2):=by
        apply Fin.ext
        have h:=congrArg Fin.val he
        change 2+(finProdFinEquiv (x.1,A x.2)).val=2+(finProdFinEquiv (y.1,A y.2)).val at h
        omega
      have hxy:=finProdFinEquiv.injective he'
      have h1:x.1=y.1:=congrArg (fun z:Fin a×Fin (d+(d+1))=>z.1) hxy
      have h2:A x.2=A y.2:=congrArg (fun z:Fin a×Fin (d+(d+1))=>z.2) hxy
      have hside:Function.Injective A:=by
        intro u v h
        by_cases hu:u=0 <;> by_cases hv:v=0
        · exact hu.trans hv.symm
        · exfalso
          rw [show A u=Fin.castAdd (d+1) axis by simp [A,hu],show A v=Fin.natAdd d axis.castSucc by simp [A,hv]] at h
          have e:=congrArg Fin.val h
          change axis.val=d+axis.val at e
          have h:=axis.isLt;omega
        · exfalso
          rw [show A u=Fin.natAdd d axis.castSucc by simp [A,hu],show A v=Fin.castAdd (d+1) axis by simp [A,hv]] at h
          have e:=congrArg Fin.val h
          change d+axis.val=axis.val at e
          have h:=axis.isLt;omega
        · apply Fin.ext
          have hu':u.val≠0:=fun e=>hu (Fin.ext e)
          have hv':v.val≠0:=fun e=>hv (Fin.ext e)
          have h:=u.isLt;have h':=v.isLt;omega
      have h:=finProdFinEquiv.symm.injective (Prod.ext h1 (hside h2))
      subst j;rfl

theorem crossWhich_exact {d R N a:ℕ} {b:Fin d→ℕ}
    (axis:Fin d) (x:∀j:Fin (2+a*(d+(d+1))),Fin (rankedBlockRadix (crossRadix b N) R 2 a j))
    (j:GridDistinctLoop.Bank (a*2)) (k:Fin (2+a*(d+(d+1)))) (h:crossWhich axis j=some k):
    let z:=crossRankEquiv b R N a x
    RowLookup.tokens (x k).val=GridDistinctLoop.owners (crossSlotRanks axis z.2.2) j:=by
  dsimp only
  let z:=crossRankEquiv b R N a x
  cases j with
  | scratch j=>simp [crossWhich] at h
  | value j=>
    let y:Fin a×Fin 2:=finProdFinEquiv.symm j
    have hk:k=crossRoute d a (finProdFinEquiv (j,axis.castSucc.succ)):=by
      have e:=Option.some.inj h
      change Fin.natAdd 2 (finProdFinEquiv (y.1,if y.2=0 then Fin.castAdd (d+1) axis else Fin.natAdd d axis.castSucc))=k at e
      rw [←e]
      unfold crossRoute
      rw [Equiv.symm_apply_apply,Fin.cases_succ,Fin.lastCases_castSucc]
    rw [hk,crossRoute_exact x axis]
    unfold cellRank
    rw [Equiv.symm_apply_apply,Fin.cases_succ,Fin.lastCases_castSucc]
    change RowLookup.tokens (((cells (.inr (.inr (z.1,z.2.1,axis,z.2.2))) j).2.1 axis).val)=RowLookup.tokens (crossSlotRanks axis z.2.2 j)
    simp only [cells,crossCells,crossSlotRanks]
    split <;> rfl

end SharpSparseBases.Algorithm.Binary.GridGeometryAlias
