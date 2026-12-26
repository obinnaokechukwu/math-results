module
public import SharpSparseBases.AlgorithmMachineGridJobKinds
public import SharpSparseBases.AlgorithmMachineLocalRouteCopy
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobs
open GridLocalPlan
variable {d a R N:ℕ} {b:Fin d→ℕ}

-- A row, d middle slot positions, and one last-column position per occurrence.
def cellRank {R N:ℕ} (q:Job (Fin R) (Fin N) b a) (c:Fin (arity q*(d+2))):ℕ:=
  let z:Fin (arity q)×Fin (d+2):=finProdFinEquiv.symm c
  let p:=cells q z.1
  Fin.cases p.1.val (Fin.lastCases p.2.2.val (fun i=>(p.2.1 i).val)) z.2

def rawRoute (d:ℕ):Fin (1*(d+2))→Fin (1+1*(d+1)):=
  fun c=>Fin.cases (Fin.castAdd _ 0)
    (fun i=>Fin.natAdd 1 (finProdFinEquiv (0,i))) (finProdFinEquiv.symm c).2

def withinRoute (d:ℕ):Fin (2*(d+2))→Fin (1+2*(d+1)):=
  fun c=>let z:Fin 2×Fin (d+2):=finProdFinEquiv.symm c
    Fin.cases (Fin.castAdd _ 0) (fun i=>Fin.natAdd 1 (finProdFinEquiv (z.1,i))) z.2

def crossRoute (d a:ℕ):Fin ((a*2)*(d+2))→Fin (2+a*(d+(d+1))):=
  fun c=>let z:Fin (a*2)×Fin (d+2):=finProdFinEquiv.symm c
    let j:Fin a×Fin 2:=finProdFinEquiv.symm z.1
    Fin.cases (Fin.castAdd _ j.2)
      (fun i=>Fin.natAdd 2 (finProdFinEquiv (j.1,
        Fin.lastCases (Fin.natAdd d (Fin.last d))
          (fun k=>if j.2=0 then Fin.castAdd _ k else Fin.natAdd d k.castSucc) i))) z.2

theorem rawRoute_exact (x:∀i:Fin (1+1*(d+1)),Fin (blockRadix b R N 1 1 i))
    (c:Fin (1*(d+2))):
    (x (rawRoute d c)).val=cellRank (a:=a) (.inl (rawRankEquiv b R N x)) c:=by
  let q:=rawRankEquiv b R N x
  have H (t:Fin (d+2)):
      (x (Fin.cases (Fin.castAdd _ 0) (fun i=>Fin.natAdd 1 (finProdFinEquiv (0,i))) t)).val=
      Fin.cases q.1.val (Fin.lastCases q.2.2.val (fun i=>(q.2.1 i).val)) t:=by
    refine Fin.cases ?_ (fun i=>?_) t
    · rfl
    · refine Fin.lastCases ?_ (fun j=>?_) i <;> simp only [Fin.cases_succ,Fin.lastCases_last,Fin.lastCases_castSucc] <;> rfl
  exact H (finProdFinEquiv.symm c).2

theorem withinRoute_exact (x:∀i:Fin (1+2*(d+1)),Fin (blockRadix b R N 1 2 i))
    (c:Fin (2*(d+2))):
    (x (withinRoute d c)).val=cellRank (a:=a) (.inr (.inl (withinRankEquiv b R N x))) c:=by
  let q:=withinRankEquiv b R N x
  have H (j:Fin 2) (t:Fin (d+2)):
      (x (Fin.cases (Fin.castAdd _ 0) (fun i=>Fin.natAdd 1 (finProdFinEquiv (j,i))) t)).val=
      Fin.cases (withinCells q.1 q.2.1 q.2.2 j).1.val
        (Fin.lastCases (withinCells q.1 q.2.1 q.2.2 j).2.2.val
          (fun i=>((withinCells q.1 q.2.1 q.2.2 j).2.1 i).val)) t:=by
    fin_cases j
    all_goals
      refine Fin.cases ?_ (fun i=>?_) t
      · rfl
      · refine Fin.lastCases ?_ (fun j=>?_) i <;> simp only [Fin.cases_succ,Fin.lastCases_last,Fin.lastCases_castSucc] <;> rfl
  exact H (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2

theorem crossRoute_exact (x:∀i:Fin (2+a*(d+(d+1))),Fin (rankedBlockRadix (crossRadix b N) R 2 a i))
    (i:Fin d) (c:Fin ((a*2)*(d+2))):
    let z:=crossRankEquiv b R N a x
    (x (crossRoute d a c)).val=cellRank (.inr (.inr (z.1,z.2.1,i,z.2.2))) c:=by
  dsimp only
  let q:=crossRankEquiv b R N a x
  have H (j:Fin a×Fin 2) (t:Fin (d+2)):
      (x (Fin.cases (Fin.castAdd _ j.2)
      (fun i=>Fin.natAdd 2 (finProdFinEquiv (j.1,Fin.lastCases (Fin.natAdd d (Fin.last d))
         (fun k=>if j.2=0 then Fin.castAdd _ k else Fin.natAdd d k.castSucc) i))) t)).val=
        let p:=if j.2=0 then (q.1,(q.2.2 j.1).1,(q.2.2 j.1).2.2)
          else (q.2.1,(q.2.2 j.1).2.1,(q.2.2 j.1).2.2)
        Fin.cases p.1.val (Fin.lastCases p.2.2.val (fun i=>(p.2.1 i).val)) t:=by
    rcases j with ⟨j,side⟩
    fin_cases side
    all_goals
      refine Fin.cases ?_ (fun i=>?_) t
      · rfl
      · refine Fin.lastCases ?_ (fun j=>?_) i
        · simp [q,crossRankEquiv,rankedBlockEquiv,crossFieldsEquiv,crossEquiv,pointEquiv,Fin.lastCases]
          rw [show Fin.last (d+1)=(Fin.last d).succ from rfl,Fin.cases_succ,Fin.cases_succ]
          rw [Fin.reverseInduction_last,Fin.reverseInduction_last]
        · simp [q,crossRankEquiv,rankedBlockEquiv,crossFieldsEquiv,crossEquiv,pointEquiv,Fin.lastCases]
          rw [Fin.reverseInduction_castSucc]
  exact H (finProdFinEquiv.symm (finProdFinEquiv.symm c).1) (finProdFinEquiv.symm c).2

theorem routed_rank_copy {K J:ℕ} (route:Fin J→Fin K) (digits:Fin K→ℕ)
    (hJ:0<J) (v:LocalRouteCopy.Reg):
    let src:=fun i=>RowLookup.tokens (digits i)
    let start:Fin J:=⟨0,hJ⟩
    ConditionalTM2.Ticks (Turing.TM2.step (LocalRouteCopy.machine route)) (LocalRouteCopy.priceFrom route start src)
      (LocalRouteCopy.cfg (some (LocalRouteCopy.firstPhase J)) v src (fun _=>[]))
      (LocalRouteCopy.cfg none none src (fun i=>RowLookup.tokens (digits (route i)))):=by
  dsimp only
  have h:=LocalRouteCopy.encoded_from route ⟨0,hJ⟩ (fun i=>RowLookup.tokens (digits i)) (fun _=>[]) v
  simpa [LocalRouteCopy.firstPhase,hJ] using h

end SharpSparseBases.Algorithm.Binary.GridJobs
