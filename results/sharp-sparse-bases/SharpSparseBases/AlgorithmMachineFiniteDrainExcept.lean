module
public import SharpSparseBases.AlgorithmMachineFiniteDrainInventory
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CountedStackCompiler
open Function Turing Turing.TM2to1 CountedTapeShuttle
open ConditionalTM2 (Ticks)
variable {K Λ σ:Type} {Γ:K→Type} [DecidableEq K]
theorem statement_size_at {s:∀k,List (Γ k)} (q:TM2.Stmt Γ Λ σ) (v:σ) (j:K):
    ((TM2.stepAux q v s).stk j).length≤(s j).length+stackCalls q:=by
  induction q using stmtStRec generalizing v s with
  | run k o q ih=>
    rw [step_run,stack_calls_stRun]
    have h:(Function.update s k (stWrite v (s k) o) j).length≤(s j).length+1:=by
      by_cases e:j=k
      · subst j;rw [Function.update_self];exact stack_write_length v (s k) o
      · rw [Function.update_of_ne e];omega
    exact (ih _).trans (by omega)
  | load f q ih=>exact ih (f v)
  | branch f p q ip iq=>
    cases h:f v
    · simp only [TM2.stepAux,h,cond]
      exact (iq v).trans (Nat.add_le_add_left (le_max_right ..) _)
    · simp only [TM2.stepAux,h,cond]
      exact (ip v).trans (Nat.add_le_add_left (le_max_left ..) _)
  | goto=>simp [stackCalls,TM2.stepAux]
  | halt=>simp [stackCalls,TM2.stepAux]
theorem run_bound_at (M:Λ→TM2.Stmt Γ Λ σ) {c d:TM2.Cfg Γ Λ σ} {t:ℕ}
    (h:Ticks (TM2.step M) t c d) (B:ℕ) (hB:∀p,stackCalls (M p)≤B) (j:K):
    (d.stk j).length≤(c.stk j).length+t*B:=by
  induction h with
  | nil c=>simp
  | @cons t c d e hd th ih=>
    obtain ⟨q,v,s⟩:=c
    cases q with
    | none=>simp [TM2.step] at hd
    | some q=>
      simp only [TM2.step,Option.some.injEq] at hd
      subst d
      have h0:=statement_size_at (s:=s) (M q) v j
      have h1:=hB q
      rw [Nat.succ_mul]
      change (e.stk j).length≤(s j).length+(t*B+B)
      omega
end SharpSparseBases.Algorithm.Binary.CountedStackCompiler
namespace SharpSparseBases.Algorithm.Binary.FiniteDrain
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
theorem from_bank_except {B:Type} {K:ℕ} [DecidableEq B] (slots:Fin K→B) (hs:Function.Injective slots)
    (i:Fin K) (s:B→List Bool) (v:Register) (U:ℕ) (hU:∀ j,(s (slots j)).length≤U):
    ∃ n≤(K-i.val)*(U+1)+1,Ticks (TM2.step (machine slots)) n
      (cfg (some (.pop i)) v s)
      (cfg none none (clearedFrom slots i.val s)) :=by
  let s':=Function.update s (slots i) []
  have h:=drain_word slots i s (s (slots i)) rfl v
  by_cases hj:i.val+1<K
  · have hn:next i=.pop ⟨i.val+1,hj⟩:=by simp [next,hj]
    rw [hn] at h
    have hU':∀ j,(s' (slots j)).length≤U:=by
      intro j;by_cases hk:slots j=slots i <;> simp [s',hk,hU]
    obtain ⟨n,hn',hr⟩ :=from_bank_except slots hs ⟨i.val+1,hj⟩ s' none U hU'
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
    have hh:=hU i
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
    · rw [show K-i.val=1 by omega,Nat.one_mul];have hh:=hU i;omega
    · rw [←he];exact ticks_join h (ticks_one hhalt)
termination_by K-i.val
decreasing_by omega
theorem encoded_except {B:Type} {K:ℕ} [DecidableEq B] (slots:Fin K→B) (hs:Function.Injective slots)
    (s:B→List Bool) (v:Register) (U:ℕ) (hU:∀ j,(s (slots j)).length≤U):
    ∃ n≤K*(U+1)+1,Ticks (TM2.step (machine slots)) n
      (cfg (some (start K)) v s) (cfg none none (clearedFrom slots 0 s)) :=by
  by_cases hK:0<K
  · simpa [start,hK] using from_bank_except slots hs ⟨0,hK⟩ s v U hU
  · have h:K=0:=by omega
    subst K
    have he:clearedFrom slots 0 s=s:=by
      funext k;unfold clearedFrom
      have hn:¬∃ j:Fin 0,0≤j.val ∧ k=slots j:=by rintro ⟨j,_⟩;exact Nat.not_lt_zero _ j.isLt
      rw [ite_eq_right hn]
    rw [he];exact ⟨1,by simp,ticks_one (by simp [start,machine,cfg,TM2.step,TM2.stepAux])⟩
theorem encoded_frame_except {B:Type} {K:ℕ} [DecidableEq B] (slots:Fin K→B) (hs:Function.Injective slots)
    (s:B→List Bool) (v:Register) (U:ℕ) (hU:∀ j,(s (slots j)).length≤U):
    ∃ n≤K*(U+1)+1,∃ z,
      Ticks (TM2.step (machine slots)) n (cfg (some (start K)) v s) z ∧
      z.l=none ∧ z.var=none ∧
      (∀ j,z.stk (slots j)=[]) ∧ (∀ k,(∀ j,k≠slots j)→z.stk k=s k) :=by
  obtain ⟨n,hn,h⟩:=encoded_except slots hs s v U hU
  refine ⟨n,hn,_,h,rfl,rfl,?_,?_⟩
  · intro j;unfold cfg clearedFrom;simp only
    rw [ite_eq_left ⟨j,Nat.zero_le _,rfl⟩]
  · intro k hk;unfold cfg clearedFrom;simp only
    rw [ite_eq_right (by rintro ⟨j,_,h⟩;exact hk j h)]
theorem actual_clear_except {B:Type} [DecidableEq B] [Fintype B] (keep:B→Bool)
    (s:B→List Bool) (r:Register) (U:ℕ) (hU:∀k,keep k=false→(s k).length≤U):
    let slots:=scratchSlots keep
    ∃ n≤Fintype.card B*(U+1)+1,∃ z,
      Ticks (TM2.step (machine slots)) n (cfg (some (start (Fintype.card (Scratch keep)))) r s) z ∧
        z.l=none ∧ z.var=none ∧ ∀k,z.stk k=(if keep k then s k else []) :=by
  intro slots
  obtain ⟨n,hn,z,h,hl,hv,hclear,hkeep⟩:=encoded_frame_except slots (scratchSlots_inj keep) s r U
    (fun j=>hU _ ((scratchSlots_exact keep _).mp ⟨j,rfl⟩))
  refine ⟨n,hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (scratchSlots_count keep)) _),z,h,hl,hv,?_⟩
  intro k
  cases hk:keep k
  · obtain ⟨j,rfl⟩:=(scratchSlots_exact keep k).mpr hk
    simpa [hk] using hclear j
  · exact (hkeep k (by intro j h;have he:keep k=false:=(scratchSlots_exact keep k).mp ⟨j,h⟩;rw [hk] at he;contradiction)).trans (by simp)
theorem actual_clear_after_except {B P:Type} [DecidableEq B] [Fintype B] (keep:B→Bool)
    (M:P→TM2.Stmt (@Alphabet B) P Register) (a b:TM2.Cfg (@Alphabet B) P Register) (t L C:ℕ)
    (h:Ticks (TM2.step M) t a b) (hL:∀k,keep k=false→(a.stk k).length≤L) (hC:∀ p,stackCalls (M p)≤C):
    let slots:=scratchSlots keep
    ∃ n≤Fintype.card B*(L+t*C+1)+1,∃ z,
      Ticks (TM2.step (machine slots)) n (cfg (some (start (Fintype.card (Scratch keep)))) b.var b.stk) z ∧
        z.l=none ∧ z.var=none ∧ ∀k,z.stk k=(if keep k then b.stk k else []) :=by
  exact actual_clear_except keep b.stk b.var (L+t*C) (fun k hk=>(run_bound_at M h C hC k).trans (Nat.add_le_add_right (hL k hk) _))
end SharpSparseBases.Algorithm.Binary.FiniteDrain
