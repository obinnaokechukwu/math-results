module
public import SharpSparseBases.AlgorithmMachineLocalRouteCopy
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LocalRouteDrain
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
abbrev Bank:=LocalRouteCopy.Bank
inductive Phase (D:ℕ) | clear (i:Fin D) | done deriving DecidableEq, Fintype, Repr
abbrev Alphabet {S D:ℕ}:Bank S D→Type:=LocalRouteCopy.Alphabet
abbrev Reg:=Option Bool
abbrev Stmt (S D:ℕ):=TM2.Stmt (Alphabet (S:=S) (D:=D)) (Phase D) Reg
abbrev Cfg (S D:ℕ):=TM2.Cfg (Alphabet (S:=S) (D:=D)) (Phase D) Reg
def next {D:ℕ} (i:Fin D):Phase D:=if h:i.val+1<D then .clear ⟨i.val+1,h⟩ else .done
def first (D:ℕ):Phase D:=if h:0<D then .clear ⟨0,h⟩ else .done
def machine {S D:ℕ}:Phase D→Stmt S D
  | .clear i=>.pop (.dest i) (fun _ x=>x) (.branch Option.isSome (.goto fun _=>.clear i) (.goto fun _=>next i))
  | .done=>.halt
def cfg {S D:ℕ} (q:Option (Phase D)) (v:Reg) (src:Fin S→List Bool) (dest:Fin D→List Bool):Cfg S D:=
  ⟨q,v,LocalRouteCopy.owners src dest⟩

theorem stack_calls {S D:ℕ} (q:Phase D):stackCalls (machine (S:=S) q)≤1:=by
  cases q <;> simp [machine,stackCalls]

theorem pop_step {S D:ℕ} (i:Fin D) (src:Fin S→List Bool) (dest:Fin D→List Bool)
    (a:Bool) (tail:List Bool) (h:dest i=a::tail) (v:Reg):
    TM2.step machine (cfg (some (.clear i)) v src dest)=
      some (cfg (some (.clear i)) (some a) src (Function.update dest i tail)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,LocalRouteCopy.owners,h]
  funext k;cases k <;> simp [LocalRouteCopy.owners,Function.update]

theorem empty_step {S D:ℕ} (i:Fin D) (src:Fin S→List Bool) (dest:Fin D→List Bool)
    (h:dest i=[]) (v:Reg):
    TM2.step machine (cfg (some (.clear i)) v src dest)=
      some (cfg (some (next i)) none src dest) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,LocalRouteCopy.owners,h]

theorem clear_one {S D:ℕ} (i:Fin D) (src:Fin S→List Bool) (dest:Fin D→List Bool)
    (word:List Bool) (h:dest i=word) (v:Reg):
    Ticks (TM2.step machine) (word.length+1)
      (cfg (some (.clear i)) v src dest)
      (cfg (some (next i)) none src (Function.update dest i [])) := by
  induction word generalizing dest v with
  | nil=>
    have he:Function.update dest i []=dest:=by
      funext j
      by_cases hj:j=i <;> simp_all
    rw [he]
    exact ticks_one (empty_step i src dest h v)
  | cons a tail ih=>
    have h₁:=pop_step i src dest a tail h v
    have h₂:=ih (Function.update dest i tail) (by simp) (some a)
    have hh:=ticks_join (ticks_one h₁) h₂
    simpa [Function.update_idem,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

def priceFrom {D:ℕ} (i:Fin D) (dest:Fin D→List Bool):ℕ :=
  (dest i).length+1+(if h:i.val+1<D then priceFrom ⟨i.val+1,h⟩ dest else 1)
termination_by D-i.val
decreasing_by omega

theorem priceFrom_congr {D:ℕ} (i:Fin D) (dest dest':Fin D→List Bool)
    (h:∀j,i.val≤j.val→dest j=dest' j):priceFrom i dest=priceFrom i dest':=by
  rw [priceFrom,priceFrom,h i (Nat.le_refl _)]
  by_cases hi:i.val+1<D
  · rw [dite_eq_left hi,dite_eq_left hi,priceFrom_congr ⟨i.val+1,hi⟩ dest dest']
    intro j hj
    apply h
    change i.val+1≤j.val at hj
    omega
  · simp [hi]
termination_by D-i.val
decreasing_by omega

theorem encoded_from {S D:ℕ} (i:Fin D) (src:Fin S→List Bool) (dest:Fin D→List Bool) (v:Reg):
    Ticks (TM2.step machine) (priceFrom i dest) (cfg (some (.clear i)) v src dest)
      (cfg none none src (fun j=>if i.val≤j.val then [] else dest j)) := by
  let dest':=Function.update dest i []
  have h₁:=clear_one i src dest (dest i) rfl v
  rw [priceFrom]
  by_cases hi:i.val+1<D
  · rw [dite_eq_left hi]
    rw [next,dite_eq_left hi] at h₁
    have h₂:=encoded_from ⟨i.val+1,hi⟩ src dest' none
    have he:priceFrom ⟨i.val+1,hi⟩ dest'=priceFrom ⟨i.val+1,hi⟩ dest:=by
      apply priceFrom_congr
      intro j hj
      have hne:j≠i:=fun h=>by subst j;change i.val+1 ≤ i.val at hj;omega
      simp [dest',hne]
    rw [he] at h₂
    have he':(fun (j:Fin D)=>if (⟨i.val+1,hi⟩:Fin D).val≤j.val then [] else dest' j)=
        (fun j=>if i.val≤j.val then [] else dest j):=by
      funext j
      by_cases hj:j=i
      · subst j;simp [dest']
      · have hn:j.val≠i.val:=fun h=>hj (Fin.ext h)
        have hiff:i.val+1≤j.val ↔ i.val≤j.val:=by omega
        simp [dest',hj,hiff]
    rw [he'] at h₂
    exact ticks_join h₁ h₂
  · rw [dite_eq_right hi]
    rw [next,dite_eq_right hi] at h₁
    have h₂:TM2.step machine (cfg (some .done) none src dest')=some (cfg none none src dest'):=rfl
    have he:dest'=(fun (j:Fin D)=>if i.val≤j.val then [] else dest j):=by
      funext j
      by_cases hj:j=i
      · subst j;simp [dest']
      · have hn:j.val≠i.val:=fun h=>hj (Fin.ext h)
        have hlt:¬i.val≤j.val:=by have:=j.isLt;omega
        simp [dest',hj,hlt]
    have hh:=ticks_join h₁ (ticks_one h₂)
    rwa [he] at hh
termination_by D-i.val
decreasing_by omega

end SharpSparseBases.Algorithm.Binary.LocalRouteDrain
