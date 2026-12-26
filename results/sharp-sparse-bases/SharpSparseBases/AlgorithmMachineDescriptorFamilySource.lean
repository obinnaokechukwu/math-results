module
public import SharpSparseBases.AlgorithmMachineDescriptorFamilyOwners
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorFamilies
open Turing StackLinker CountedStackCompiler
open DescriptorFamilyLayout
open DescriptorRankConsumer (initialRank finalRank outBank)
open DescriptorRankStream (hitRoute pairRoute penaltyRoute)
def baseState {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (k common:ℕ) (J:ℤ) (pre:List (ColumnToken B N)) (V idx:ℕ) (wire:List Bool):PenaltyTupleCore.Bank→List Bool:=
  (PenaltyTupleLoop.cfg none (PenaltySourceState.state I marks y c k pre V idx wire) [] (CellMarkPenalty.table marks)
    (fun o=>(bits V (DescriptorWeight.mag common J o)).reverse)).stk
def capWord (k:ℕ):List Bool:=OdometerInit.capsWire (DescriptorFields.shape true k)
def queryWord (k:ℕ):List Bool:=AddressPair.degreeSingle (k+2) (DescriptorFields.shape true k)
def state {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (k common:ℕ) (J:ℤ) (pre:List (ColumnToken B N)) (V idx:ℕ) (wire:List Bool)
    (h:DescriptorRankStream.Bank 1→List Bool) (p:DescriptorRankStream.Bank 3→List Bool)
    (q:DescriptorRankStream.Bank 5→List Bool):Bank→List Bool:=
  owners (baseState I marks y c k common J pre V idx wire) (capWord k) (queryWord k) (DescriptorRadixInit.dim R C N B) h p q

theorem pair_child {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (k common:ℕ) (J:ℤ) (pre:List (ColumnToken B N)) (V idx:ℕ) (wire:List Bool)
    (hy:y.val=0) (hc:c.val=0) (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d.val=0)
    (h:DescriptorRankStream.Bank 1→List Bool) (p:DescriptorRankStream.Bank 3→List Bool)
    (q:DescriptorRankStream.Bank 5→List Bool)
    (b:DescriptorTupleLoad.Bank) (hb:b≠none):
    state I marks y c k common J pre V idx wire h p q (pairChild b)=
      DescriptorTupleLoad.owners (DescriptorPairedLoop.state I marks i j a d k (-(J:ℚ)) pre V idx wire) [] b:=by
  cases b with
  | none=>contradiction
  | some b=>
    cases b with
    | child b=>rfl
    | work=>rfl
    | source b=>
      fin_cases b <;> simp [state,owners,baseState,PenaltyTupleLoop.cfg,PenaltyTupleCore.owners,
        DescriptorTupleLoad.owners,PenaltySourceState.state,PenaltySourceState.blank,PenaltySourceState.baseContext,
        DescriptorPairedLoop.state,DescriptorPairedLoop.context,DescriptorContext.context,FiniteFanout.owners,
        pairChild,capWord,queryWord,DescriptorWeight.mag,hy,hc,hi,hj,ha,hd]
theorem hit_child {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (k common:ℕ) (J:ℤ) (pre:List (ColumnToken B N)) (V idx:ℕ) (wire:List Bool)
    (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d.val=0)
    (h:DescriptorRankStream.Bank 1→List Bool) (p:DescriptorRankStream.Bank 3→List Bool)
    (q:DescriptorRankStream.Bank 5→List Bool)
    (b:DescriptorTupleLoad.Bank) (hb:b≠none):
    state I marks y c k common J pre V idx wire h p q (hitChild b)=
      DescriptorTupleLoad.owners (DescriptorHitLoop.state I marks y c i j a d k (common:ℚ) pre V idx wire) [] b:=by
  cases b with
  | none=>contradiction
  | some b=>
    cases b with
    | child b=>rfl
    | work=>rfl
    | source b=>
      fin_cases b <;> simp [state,owners,baseState,PenaltyTupleLoop.cfg,PenaltyTupleCore.owners,
        DescriptorTupleLoad.owners,PenaltySourceState.state,PenaltySourceState.blank,PenaltySourceState.baseContext,
        DescriptorHitLoop.state,DescriptorHitLoop.context,DescriptorContext.context,FiniteFanout.owners,
        hitChild,DescriptorWeight.mag,hi,hj,ha,hd]

def idxBank:PenaltyTupleCore.Bank:=.base (some (.source 19))
def wireBank:PenaltyTupleCore.Bank:=.base (some (.child (.writer none)))
theorem base_frame {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (k common:ℕ) (J:ℤ) (pre:List (ColumnToken B N)) (V idx idx':ℕ) (wire wire':List Bool)
    (b:PenaltyTupleCore.Bank) (hi:b≠idxBank) (hw:b≠wireBank):
    baseState I marks y c k common J pre V idx' wire' b=baseState I marks y c k common J pre V idx wire b:=by
  cases b with
  | base b=>cases b with
    | none=>rfl
    | some b=>cases b with
      | child b=>cases b with
        | core b=>cases b <;> first | rfl | (rename_i r;cases r <;> rfl)
        | writer b=>cases b with
          | none=>exact (hw rfl).elim
          | some _=>rfl
      | work=>rfl
      | source q=>
        have hq:q≠19:=fun e=>hi (by subst q;rfl)
        simp [baseState,PenaltyTupleLoop.cfg,PenaltyTupleCore.owners,DescriptorTupleLoad.owners,
          PenaltySourceState.state,FiniteFanout.owners,PenaltySourceState.blank,hq]
  | _=>rfl
theorem pair_index : ∃ r, pairSlot r=.base idxBank:=⟨.inr ⟨some (.source 19),by decide⟩,rfl⟩
theorem pair_wire : ∃ r, pairSlot r=.base wireBank:=⟨.inr ⟨some (.child (.writer none)),by decide⟩,rfl⟩
theorem hit_index : ∃ r, hitSlot r=.base idxBank:=⟨.inr ⟨some (.source 19),by decide⟩,rfl⟩
theorem hit_wire : ∃ r, hitSlot r=.base wireBank:=⟨.inr ⟨some (.child (.writer none)),by decide⟩,rfl⟩
theorem penalty_index : ∃ r, penaltySlot r=.base idxBank:=⟨.inr ⟨idxBank,by decide⟩,rfl⟩
theorem penalty_wire : ∃ r, penaltySlot r=.base wireBank:=⟨.inr ⟨wireBank,by decide⟩,rfl⟩

theorem pair_frame {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (k common:ℕ) (J:ℤ) (pre:List (ColumnToken B N)) (V idx idx':ℕ) (wire wire':List Bool)
    (h:DescriptorRankStream.Bank 1→List Bool) (p:DescriptorRankStream.Bank 3→List Bool)
    (q:DescriptorRankStream.Bank 5→List Bool) (p':DescriptorRankStream.Bank 3→List Bool)
    (b:Bank) (hf:∀ r,b≠pairSlot r):
    state I marks y c k common J pre V idx' wire' h p' q b=state I marks y c k common J pre V idx wire h p q b:=by
  cases b with
  | base b=>
    apply base_frame
    · intro e;subst b;obtain ⟨r,hr⟩:=pair_index;exact hf r hr.symm
    · intro e;subst b;obtain ⟨r,hr⟩:=pair_wire;exact hf r hr.symm
  | pairRank b=>exact (hf (.inl (.child b)) rfl).elim
  | pairWork=>exact (hf (.inl .work) rfl).elim
  | _=>rfl

theorem penalty_frame {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (k common:ℕ) (J:ℤ) (pre:List (ColumnToken B N)) (V idx idx':ℕ) (wire wire':List Bool)
    (h:DescriptorRankStream.Bank 1→List Bool) (p:DescriptorRankStream.Bank 3→List Bool)
    (q:DescriptorRankStream.Bank 5→List Bool) (q':DescriptorRankStream.Bank 5→List Bool)
    (b:Bank) (hf:∀ r,b≠penaltySlot r):
    state I marks y c k common J pre V idx' wire' h p q' b=state I marks y c k common J pre V idx wire h p q b:=by
  cases b with
  | base b=>
    apply base_frame
    · intro e;subst b;obtain ⟨r,hr⟩:=penalty_index;exact hf r hr.symm
    · intro e;subst b;obtain ⟨r,hr⟩:=penalty_wire;exact hf r hr.symm
  | penaltyRank b=>exact (hf (.inl (.child b)) rfl).elim
  | penaltyWork=>exact (hf (.inl .work) rfl).elim
  | _=>rfl

theorem hit_frame {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (k common:ℕ) (J:ℤ) (pre:List (ColumnToken B N)) (V idx idx':ℕ) (wire wire':List Bool)
    (h:DescriptorRankStream.Bank 1→List Bool) (p:DescriptorRankStream.Bank 3→List Bool)
    (q:DescriptorRankStream.Bank 5→List Bool) (h':DescriptorRankStream.Bank 1→List Bool)
    (b:Bank) (hf:∀ r,b≠hitSlot r):
    state I marks y c k common J pre V idx' wire' h' p q b=state I marks y c k common J pre V idx wire h p q b:=by
  cases b with
  | base b=>
    apply base_frame
    · intro e;subst b;obtain ⟨r,hr⟩:=hit_index;exact hf r hr.symm
    · intro e;subst b;obtain ⟨r,hr⟩:=hit_wire;exact hf r hr.symm
  | hitRank b=>exact (hf (.inl (.child b)) rfl).elim
  | hitWork=>exact (hf (.inl .work) rfl).elim
  | _=>rfl
end SharpSparseBases.Algorithm.Binary.DescriptorFamilies
