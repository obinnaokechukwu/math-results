module
public import SharpSparseBases.AlgorithmMachineGridDynamicOwners
public import SharpSparseBases.AlgorithmMachineGridJobRouting
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridDynamicOwners
open Turing GridJobs GridLocalPlan StackLinker

abbrev DestKey (d J:ℕ):=Fin (L d J)⊕(Fin J×Fin 2)

def destKey (d J:ℕ) (c:Fin (J*K d)):DestKey d J:=
  let z:Fin J×Fin (K d):=finProdFinEquiv.symm c
  Fin.cases (.inr (z.1,0)) (Fin.lastCases (.inr (z.1,1))
    (fun i=>.inl (finProdFinEquiv (z.1,i)))) z.2

def keyInverse (d J:ℕ):DestKey d J→Fin (J*K d)
  | .inl j=>let z:Fin J×Fin d:=finProdFinEquiv.symm j
    finProdFinEquiv (z.1,z.2.castSucc.succ)
  | .inr (j,side)=>finProdFinEquiv (j,if side=0 then 0 else (Fin.last d).succ)

theorem keyInverse_destKey (d J:ℕ) (c:Fin (J*K d)):
    keyInverse d J (destKey d J c)=c:=by
  let z:Fin J×Fin (K d):=finProdFinEquiv.symm c
  have H (j:Fin J) (t:Fin (K d)):
      keyInverse d J (Fin.cases (.inr (j,0)) (Fin.lastCases (.inr (j,1))
        (fun i=>.inl (finProdFinEquiv (j,i)))) t)=finProdFinEquiv (j,t):=by
    refine Fin.cases ?_ (fun i=>?_) t
    · rfl
    · refine Fin.lastCases ?_ (fun k=>?_) i
      · rw [Fin.cases_succ,Fin.lastCases_last];rfl
      · simp [keyInverse,Equiv.symm_apply_apply]
  change keyInverse d J (Fin.cases (.inr (z.1,0)) (Fin.lastCases (.inr (z.1,1))
    (fun i=>.inl (finProdFinEquiv (z.1,i)))) z.2)=c
  rw [H]
  exact Equiv.apply_symm_apply _ _

theorem destKey_injective (d J:ℕ):Function.Injective (destKey d J):=
  Function.LeftInverse.injective (keyInverse_destKey d J)

def keySlot {d J:ℕ}:DestKey d J→Bank d J
  | .inl i=>supportSlot (.slot i)
  | .inr (j,b)=>.inl (.inl (.inl (.inl (.inl (.source (Fin.natAdd (L d J)
      (Fin.natAdd (L d J) (finProdFinEquiv (j,b)))))))))

theorem keySlot_injective {d J:ℕ}:Function.Injective (@keySlot d J):=by
  intro i j h
  cases i <;> cases j <;> simp_all [keySlot,supportSlot]

def destSlot (d J:ℕ):Fin (J*K d)→Bank d J:=keySlot ∘ destKey d J
theorem destSlot_injective (d J:ℕ):Function.Injective (destSlot d J):=
  keySlot_injective.comp (destKey_injective d J)

abbrev RouteBank (d J M:ℕ):=Bank d J⊕(Fin M⊕Unit)
abbrev RouteAlphabet {d J M:ℕ} (_:RouteBank d J M):=Bool
def routeSlot {d J M:ℕ}:LocalRouteCopy.Bank M (J*K d)→RouteBank d J M
  | .source i=>.inr (.inl i)
  | .dest i=>.inl (destSlot d J i)
  | .work=>.inr (.inr ())
def routeLayout (d J M:ℕ):Layout (LocalRouteCopy.Alphabet (S:=M) (D:=J*K d)) (RouteAlphabet (d:=d) (J:=J) (M:=M)):=
  ⟨⟨routeSlot,by
    intro i j h
    cases i <;> cases j <;> simp_all [routeSlot]
    exact destSlot_injective d J h⟩,fun _=>Equiv.refl Bool⟩

theorem destSlot_row (d J:ℕ) (j:Fin J):
    destSlot d J (finProdFinEquiv (j,(0:Fin (K d))))=
      keySlot (.inr (j,0)):=by unfold destSlot destKey;rw [Function.comp_apply,Equiv.symm_apply_apply];rfl
theorem destSlot_mid (d J:ℕ) (j:Fin J) (i:Fin d):
    destSlot d J (finProdFinEquiv (j,i.castSucc.succ))=
      supportSlot (.slot (finProdFinEquiv (j,i))) :=by
  unfold destSlot destKey
  rw [Function.comp_apply,Equiv.symm_apply_apply,Fin.cases_succ,Fin.lastCases_castSucc]
  rfl
theorem destSlot_last (d J:ℕ) (j:Fin J):
    destSlot d J (finProdFinEquiv (j,(Fin.last d).succ))=
      keySlot (.inr (j,1)):=by
  unfold destSlot destKey
  rw [Function.comp_apply,Equiv.symm_apply_apply,Fin.cases_succ,Fin.lastCases_last]

end SharpSparseBases.Algorithm.Binary.GridDynamicOwners
