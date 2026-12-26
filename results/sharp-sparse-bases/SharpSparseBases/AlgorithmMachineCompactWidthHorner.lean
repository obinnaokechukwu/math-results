module
public import SharpSparseBases.AlgorithmMachineUnaryHornerCircuitBound
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactWidthHorner
open UnaryHornerCircuit
open ConditionalTM2 (Ticks)
open scoped BigOperators
def widthKey (L:ℕ):Fin (2*L+2):=⟨L+1,by omega⟩
def sizeKey (L:ℕ):Fin (2*L+2):=⟨0,by omega⟩
def accKey (L i:ℕ) (hi:i≤L):Fin (2*L+2):=⟨i+1,by omega⟩
def coeffKey {L:ℕ} (i:Fin L):Fin (2*L+2):=⟨L+2+i.val,by omega⟩
def gates {L:ℕ} (i:Fin L):Gate (2*L+2):=
  ⟨![accKey L i.val (by omega),sizeKey L,coeffKey i],accKey L (i.val+1) (by omega)⟩
def seed (p:Polynomial ℕ) (L S:ℕ) (i:Fin (2*L+2)):ℕ:=
  if i.val=0 then S else if L + 2 ≤ i.val then p.coeff (2*L+1-i.val) else 0
theorem seed_size (p:Polynomial ℕ) (L S:ℕ):seed p L S (sizeKey L)=S:=rfl
theorem seed_acc (p:Polynomial ℕ) (L S i:ℕ) (hi:i≤L):seed p L S (accKey L i hi)=0:=by simp [seed,accKey];omega
theorem seed_coeff (p:Polynomial ℕ) (L S:ℕ) (i:Fin L):
    seed p L S (coeffKey i)=p.coeff (L-1-i.val):=by
  change (if L+2+i.val=0 then S else if L+2 ≤ L+2+i.val then p.coeff (2*L+1-(L+2+i.val)) else 0)=_
  rw [ite_eq_right (by omega),ite_eq_left (by omega)]
  congr 1;omega
theorem gates_injective (L:ℕ):Function.Injective (fun i:Fin L=>(gates i).dst):=by
  intro i j h;apply Fin.ext;have hh:=congrArg Fin.val h;change i.val+1+1=j.val+1+1 at hh;omega
theorem seed_fresh (p:Polynomial ℕ) (L S:ℕ):freshFrom gates 0 (seed p L S):=by
  intro j _;exact seed_acc p L S (j.val+1) (by omega)
theorem gate_result {L:ℕ} (v:Fin (2*L+2)→ℕ) (i:Fin L):
    UnaryHornerGate.result (gates i).route v=v (accKey L i.val (by omega))*v (sizeKey L)+v (coeffKey i):=by
  rfl
theorem result_eval (p:Polynomial ℕ) (L S i:ℕ) (hi:i≤L) (v:Fin (2*L+2)→ℕ)
    (hs:v (sizeKey L)=S)
    (hc:∀ j:Fin L,v (coeffKey j)=p.coeff (L-1-j.val)):
    evalFrom gates i v (widthKey L)=v (accKey L i hi)*S^(L-i)+
      ∑ j ∈ Finset.range (L-i),p.coeff j*S^j:=by
  by_cases hj:i<L
  · rw [evalFrom,dite_eq_left hj]
    let j:Fin L:=⟨i,hj⟩
    let u:=update (gates j) v
    have hu:u (sizeKey L)=S:=by
      unfold u update
      rw [Function.update_of_ne (show sizeKey L≠(gates j).dst by intro he;have hh:=congrArg Fin.val he;change 0=i+1+1 at hh;omega)]
      exact hs
    have huc:∀ k:Fin L,u (coeffKey k)=p.coeff (L-1-k.val):=by
      intro k
      unfold u update
      rw [Function.update_of_ne (show coeffKey k≠(gates j).dst by intro he;have hh:=congrArg Fin.val he;change L+2+k.val=i+1+1 at hh;omega)]
      exact hc k
    have ha:u (accKey L (i+1) (by omega))=v (accKey L i hi)*S+p.coeff (L-1-i):=by
      unfold u update
      change Function.update v (gates j).dst _ (gates j).dst=_
      rw [Function.update_self,gate_result,hs,hc]
    rw [result_eval p L S (i+1) (by omega) u hu huc,ha,show L-i=(L-(i+1))+1 by omega,
      Finset.sum_range_succ,pow_succ]
    have he:L-1-i=L-(i+1):=by omega
    rw [he]
    ring
  · have e:i=L:=by omega
    subst i
    rw [evalFrom,dite_eq_right (by omega)]
    simp [widthKey,accKey]
termination_by L-i
theorem encoded (p:Polynomial ℕ) (S:ℕ):
    let L:=p.natDegree+1
    Ticks (Turing.TM2.step (machine (gates (L:=L)))) (priceFrom gates 0 (seed p L S))
      (cfg (some (entry (L:=L) 0)) (seed p L S))
      (cfg none (evalFrom gates 0 (seed p L S))) ∧
      evalFrom gates 0 (seed p L S) (widthKey L)=p.eval S:=by
  intro L
  refine ⟨encoded_from gates 0 _ (seed_fresh p L S) (gates_injective L),?_⟩
  rw [result_eval p L S 0 (by omega) _ (seed_size p L S) (seed_coeff p L S),
    seed_acc]
  simp only [Nat.sub_zero,Nat.zero_mul,Nat.zero_add]
  exact (Polynomial.eval_eq_sum_range S).symm
end SharpSparseBases.Algorithm.Binary.CompactWidthHorner
