module
public import SharpSparseBases.AlgorithmMachineDescriptorCandidateRearm
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorCandidateRearm
open DescriptorFamilies
open DescriptorRankConsumer (initialRank)
theorem exact_ready_base {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (k common:ℕ) (J:ℤ) (oldFull full:List (ColumnToken B N)) (V oldIdx idx:ℕ)
    (oldWire:List Bool) (hl:oldFull.length=full.length) (b:PenaltyTupleCore.Bank)
    (hp:.base b≠prefixBank) (hi:.base b≠indexBank) (hw:.base b≠jobBank):
    baseState I marks y c k common J oldFull V oldIdx oldWire b=
      baseState I marks y c k common J full V idx [false] b:=by
  cases b with
  | base b=>cases b with
    | none=>rfl
    | some b=>cases b with
      | work=>rfl
      | child b=>cases b with
        | writer b=>cases b with
          | none=>exact (hw rfl).elim
          | some _=>rfl
        | core b=>cases b with
          | raw b=>cases b <;> first | rfl | exact (hp rfl).elim
          | desc b=>cases b <;> rfl
          | _=>rfl
      | source b=>
        have hb:b≠19:=fun e=>hi (by subst b;rfl)
        simp only [baseState,PenaltyTupleLoop.cfg,PenaltyTupleCore.owners,DescriptorTupleLoad.owners,
          PenaltySourceState.state,FiniteFanout.owners,PenaltySourceState.blank,Function.update_of_ne hb,
          PenaltySourceState.baseContext,DescriptorContext.context,hl]
  | _=>rfl
theorem ready_source {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (k common:ℕ) (J:ℤ) (oldFull full:List (ColumnToken B N)) (V oldIdx idx:ℕ)
    (oldWire:List Bool) (hl:oldFull.length=full.length)
    (h:DescriptorRankStream.Bank 1→List Bool) (p:DescriptorRankStream.Bank 3→List Bool) (q:DescriptorRankStream.Bank 5→List Bool)
    (pre:List Bool):
    let D:=DescriptorRadixInit.dim R C N B
    let old:=state I marks y c k common J oldFull V oldIdx oldWire h p q
    let fin:=state I marks y c k common J full V idx [false] (initialRank (K:=1) D).stk (initialRank (K:=3) D).stk (initialRank (K:=5) D).stk
    ready old pre (List.replicate idx false)=Function.update fin prefixBank pre:=by
  intro D old fin
  funext b
  cases b with
  | dim i=>rfl
  | pairCap=>rfl
  | pairQuery=>rfl
  | hitWork=>rfl
  | pairWork=>rfl
  | penaltyWork=>rfl
  | hitRank b=>cases b <;> first | rfl | (rename_i a;cases a <;> rfl)
  | pairRank b=>cases b <;> first | rfl | (rename_i a;cases a <;> rfl)
  | penaltyRank b=>cases b <;> first | rfl | (rename_i a;cases a <;> rfl)
  | base b=>
    by_cases hp:DescriptorFamilyLayout.Bank.base b=prefixBank
    · rw [show ready old pre (List.replicate idx false) (.base b)=pre by rw [hp];rfl,hp,Function.update_self]
    · by_cases hi:DescriptorFamilyLayout.Bank.base b=indexBank
      · rw [hi];rfl
      · by_cases hw:DescriptorFamilyLayout.Bank.base b=jobBank
        · rw [hw];rfl
        · have hk:keep (.base b)=true:=by simp [keep,hp,hi,hw]
          have h1:DescriptorFamilyLayout.Bank.base b≠.hitRank .out:=by intro e;cases e
          have h2:DescriptorFamilyLayout.Bank.base b≠.pairRank .out:=by intro e;cases e
          have h3:DescriptorFamilyLayout.Bank.base b≠.penaltyRank .out:=by intro e;cases e
          rw [ready,Function.update_of_ne hi,Function.update_of_ne hp,seeded,Function.update_of_ne hw,
            Function.update_of_ne h3,Function.update_of_ne h2,Function.update_of_ne h1,cleared,ite_eq_left hk,Function.update_of_ne hp]
          exact exact_ready_base I marks y c k common J oldFull full V oldIdx idx oldWire hl b hp hi hw
end SharpSparseBases.Algorithm.Binary.DescriptorCandidateRearm
