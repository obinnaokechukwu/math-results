module
public import SharpSparseBases.AlgorithmMachineGridJobIteration
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSharedScore
open Turing StackLinker GridDynamicOwners
inductive Component | den | pos | neg deriving DecidableEq,Fintype,Repr
inductive Shared (d:ℕ)
  | radix (i:Fin (d+2)) | support (i:Fin d) | data
  | B | RT | zero | one | ledger (b:Bool) (c:Component)
deriving DecidableEq,Fintype,Repr
def ledgerWord (b:Bool):Component→GridOnlineStep.Word
  | .den=>if b then .newD else .oldD
  | .pos=>if b then .newP else .oldP
  | .neg=>if b then .newN else .oldN
theorem ledgerWord_inj:Function.Injective (fun z:Bool×Component=>ledgerWord z.1 z.2):=by decide
def localHome {d J M:ℕ}:Shared d→GridJobIteration.Bank d J M
  | .radix i=>.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr (.radix i))))))))
  | .support i=>.inl (.inl (.inl (.inr (.axis i))))
  | .data=>.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr .data)))))))
  | .B=>.inl (.inr (.inl (.inl .B)))
  | .RT=>.inl (.inr (.inl (.inl .RT)))
  | .zero=>.inl (.inr (.inl (.inl .zero)))
  | .one=>.inl (.inr (.inl (.inl .one)))
  | .ledger b c=>.inl (.inr (.inr (.inl (ledgerWord b c))))
theorem localHome_inj {d J M:ℕ}:Function.Injective (@localHome d J M):=by
  intro i j h
  cases i <;> cases j <;> simp_all [localHome]
  rename_i b c b' c'
  have e: (b,c)=(b',c'):=ledgerWord_inj h
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

def parityShared {d:ℕ} (b:Bool):Shared d→Shared d
  | .ledger j c=>.ledger (if b then !j else j) c
  | k=>k
theorem parityShared_involutive {d:ℕ} (b:Bool):Function.Involutive (parityShared (d:=d) b):=by
  intro k;cases b <;> cases k <;> simp [parityShared]
def home {d J M:ℕ} (b:Bool):Shared d→GridJobIteration.Bank d J M:=localHome ∘ parityShared b
theorem home_inj {d J M:ℕ} (b:Bool):Function.Injective (@home d J M b):=
  localHome_inj.comp (parityShared_involutive b).injective
noncomputable def select {d J M:ℕ} (b:Bool) (k:GridJobIteration.Bank d J M):Option (Shared d):=
  if h:∃ j,home b j=k then some (Classical.choose h) else none
theorem select_spec {d J M:ℕ} (b:Bool) (k:GridJobIteration.Bank d J M) (j:Shared d):
    select b k=some j↔home b j=k:=by
  classical
  unfold select
  split
  · rename_i h
    constructor
    · intro e
      have he:=Option.some.inj e
      rw [←he];exact Classical.choose_spec h
    · intro e
      exact congrArg some (home_inj b ((Classical.choose_spec h).trans e.symm))
  · rename_i h
    constructor
    · intro e;cases e
    · intro e;exact False.elim (h ⟨j,e⟩)
theorem select_home {d J M:ℕ} (b:Bool) (j:Shared d):
    select b (@home d J M b j)=some j:=(select_spec b _ _).mpr rfl

end SharpSparseBases.Algorithm.Binary.GridSharedScore
