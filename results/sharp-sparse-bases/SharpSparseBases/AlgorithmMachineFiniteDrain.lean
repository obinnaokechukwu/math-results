module
public import SharpSparseBases.AlgorithmMachineCountedStackCompiler
import Mathlib.Tactic

/-! Physical finite-bank retirement. The inventory is fixed finite
control, not a dynamically indexed list of words. Every symbol in
each listed bank is popped and each empty test is charged. Unlisted
owners are exactly framed. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.FiniteDrain
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Phase (K:ℕ) | pop (i:Fin K) | done deriving DecidableEq,Repr,Fintype,Inhabited
abbrev Alphabet {B:Type} (_:B):=Bool
abbrev Register:=Option Bool
abbrev Cfg (B:Type) (K:ℕ):=TM2.Cfg (@Alphabet B) (Phase K) Register
abbrev Stmt (B:Type) (K:ℕ):=TM2.Stmt (@Alphabet B) (Phase K) Register
def start (K:ℕ):Phase K:=if h:0<K then .pop ⟨0,h⟩ else .done
def next {K:ℕ} (i:Fin K):Phase K:=if h:i.val+1<K then .pop ⟨i.val+1,h⟩ else .done
def machine {B:Type} {K:ℕ} (slots:Fin K→B):Phase K→Stmt B K
  | .pop i=>.pop (slots i) (fun _ x=>x) (.goto fun | none=>next i | some _=>.pop i)
  | .done=>.load (fun _=>none) .halt
def cfg {B:Type} {K:ℕ} (p:Option (Phase K)) (v:Register) (s:B→List Bool):Cfg B K:=⟨p,v,s⟩
def clearedFrom {B:Type} {K:ℕ} [DecidableEq B] (slots:Fin K→B) (i:ℕ) (s:B→List Bool):B→List Bool:=
  fun k=>if ∃ j:Fin K,i≤j.val ∧ k=slots j then [] else s k
theorem stack_calls {B:Type} {K:ℕ} (slots:Fin K→B) (p:Phase K):stackCalls (machine slots p)≤1:=by cases p <;> simp [machine,stackCalls]
set_option linter.unusedSimpArgs false in
theorem drain_word {B:Type} {K:ℕ} [DecidableEq B] (slots:Fin K→B) (i:Fin K)
    (s:B→List Bool) (word:List Bool) (h:s (slots i)=word) (v:Register):
    Ticks (TM2.step (machine slots)) (word.length+1) (cfg (some (.pop i)) v s)
      (cfg (some (next i)) none (Function.update s (slots i) [])) :=by
  induction word generalizing s v with
  | nil=>
    have he:Function.update s (slots i) []=s:=by
      funext k;by_cases hk:k=slots i <;> simp [Function.update,hk,h]
    rw [he]
    apply ticks_one
    simp [machine,TM2.step,TM2.stepAux,cfg,h]
  | cons x xs ih=>
    let s':=Function.update s (slots i) xs
    have h₁:TM2.step (machine slots) (cfg (some (.pop i)) v s)=some (cfg (some (.pop i)) (some x) s'):=by
      simp [machine,TM2.step,TM2.stepAux,cfg,h,s']
    have h₂:=ih s' (by simp [s']) (some x)
    have he:Function.update s' (slots i) []=Function.update s (slots i) []:=by simp [s']
    rw [he] at h₂
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Ticks.cons h₁ h₂
theorem from_bank {B:Type} {K:ℕ} [DecidableEq B] (slots:Fin K→B) (hs:Function.Injective slots)
    (i:Fin K) (s:B→List Bool) (v:Register) (U:ℕ) (hU:∀ k,(s k).length≤U):
    ∃ n≤(K-i.val)*(U+1)+1,Ticks (TM2.step (machine slots)) n
      (cfg (some (.pop i)) v s)
      (cfg none none (clearedFrom slots i.val s)) :=by
  let s':=Function.update s (slots i) []
  have h:=drain_word slots i s (s (slots i)) rfl v
  by_cases hj:i.val+1<K
  · have hn:next i=.pop ⟨i.val+1,hj⟩:=by simp [next,hj]
    rw [hn] at h
    have hU':∀ k,(s' k).length≤U:=by
      intro k;by_cases hk:k=slots i <;> simp [s',hk,hU]
    obtain ⟨n,hn',hr⟩:=from_bank slots hs ⟨i.val+1,hj⟩ s' none U hU'
    have he:clearedFrom slots (i.val+1) s'=clearedFrom slots i.val s:=by
      funext k
      unfold clearedFrom
      by_cases hki:k=slots i
      · subst k
        have hc:∃ j:Fin K,i.val≤j.val ∧ slots i=slots j:=⟨i,Nat.le_refl _,rfl⟩
        have hno:¬∃ j:Fin K,i.val+1≤j.val ∧ slots i=slots j:=by
          rintro ⟨j,hj,hij⟩
          have e:=congrArg Fin.val (hs hij)
          omega
        rw [ite_eq_right hno,ite_eq_left hc]
        simp [s']
      · have hh:(∃ j:Fin K,i.val+1≤j.val ∧ k=slots j)↔∃ j:Fin K,i.val≤j.val ∧ k=slots j:=by
          constructor
          · rintro ⟨j,hj,hk⟩;exact ⟨j,by omega,hk⟩
          · rintro ⟨j,hj,hk⟩
            refine ⟨j,?_,hk⟩
            have hn:j≠i:=fun he=>hki (hk.trans (congrArg slots he))
            have hh:j.val≠i.val:=fun h=>hn (Fin.ext h)
            omega
        by_cases hn:∃ j:Fin K,i.val+1≤j.val ∧ k=slots j
        · rw [ite_eq_left hn,ite_eq_left (hh.mp hn)]
        · rw [ite_eq_right hn,ite_eq_right (fun h=>hn (hh.mpr h))]
          simp [s',hki]
    rw [he] at hr
    refine ⟨(s (slots i)).length+1+n,?_,ticks_join h hr⟩
    have hh:=hU (slots i)
    change n≤(K-(i.val+1))*(U+1)+1 at hn'
    rw [show K-i.val=K-(i.val+1)+1 by omega,Nat.add_mul,one_mul]
    omega
  · have hn:next i=.done:=by simp [next,hj]
    rw [hn] at h
    have he:s'=clearedFrom slots i.val s:=by
      funext k
      unfold clearedFrom
      by_cases hki:k=slots i
      · subst k
        rw [ite_eq_left ⟨i,Nat.le_refl _,rfl⟩]
        simp [s']
      · have hnone:¬∃ j:Fin K,i.val≤j.val ∧ k=slots j:=by
          rintro ⟨j,hj,hk⟩
          have hval:j.val=i.val:=by have:=j.isLt;omega
          exact hki (hk.trans (congrArg slots (Fin.ext hval)))
        rw [ite_eq_right hnone]
        simp [s',hki]
    have hhalt:TM2.step (machine slots) (cfg (some .done) none s')=some (cfg none none s'):=rfl
    refine ⟨(s (slots i)).length+1+1,?_,?_⟩
    · rw [show K-i.val=1 by omega,Nat.one_mul];have hh:=hU (slots i);omega
    · rw [←he];exact ticks_join h (ticks_one hhalt)
termination_by K-i.val
decreasing_by omega
theorem encoded {B:Type} {K:ℕ} [DecidableEq B] (slots:Fin K→B) (hs:Function.Injective slots)
    (s:B→List Bool) (v:Register) (U:ℕ) (hU:∀ k,(s k).length≤U):
    ∃ n≤K*(U+1)+1,Ticks (TM2.step (machine slots)) n
      (cfg (some (start K)) v s) (cfg none none (clearedFrom slots 0 s)) :=by
  by_cases hK:0<K
  · simpa [start,hK] using from_bank slots hs ⟨0,hK⟩ s v U hU
  · have h:K=0:=by omega
    subst K
    have he:clearedFrom slots 0 s=s:=by
      funext k;unfold clearedFrom
      have hn:¬∃ j:Fin 0,0≤j.val ∧ k=slots j:=by rintro ⟨j,_⟩;exact Nat.not_lt_zero _ j.isLt
      rw [ite_eq_right hn]
    rw [he];exact ⟨1,by simp,ticks_one (by simp [start,machine,cfg,TM2.step,TM2.stepAux])⟩
theorem encoded_frame {B:Type} {K:ℕ} [DecidableEq B] (slots:Fin K→B) (hs:Function.Injective slots)
    (s:B→List Bool) (v:Register) (U:ℕ) (hU:∀ k,(s k).length≤U):
    ∃ n≤K*(U+1)+1,∃ z,
      Ticks (TM2.step (machine slots)) n (cfg (some (start K)) v s) z ∧
      z.l=none ∧ z.var=none ∧
      (∀ j,z.stk (slots j)=[]) ∧ (∀ k,(∀ j,k≠slots j)→z.stk k=s k) :=by
  obtain ⟨n,hn,h⟩:=encoded slots hs s v U hU
  refine ⟨n,hn,_,h,rfl,rfl,?_,?_⟩
  · intro j;unfold cfg clearedFrom;simp only
    rw [ite_eq_left ⟨j,Nat.zero_le _,rfl⟩]
  · intro k hk;unfold cfg clearedFrom;simp only
    rw [ite_eq_right (by rintro ⟨j,_,h⟩;exact hk j h)]
end SharpSparseBases.Algorithm.Binary.FiniteDrain
