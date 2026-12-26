module
public import SharpSparseBases.AlgorithmMachineCrossSumChoose
public import SharpSparseBases.AlgorithmMachineCompactCopy
public import SharpSparseBases.AlgorithmMachineGridScoreOnlineCompare
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSelectRank
open Turing ConditionalTM2 StackLinker GridOnline
inductive Extra | current | best | work deriving DecidableEq,Fintype,Repr
abbrev Bank:=CrossSumChoose.Bank⊕Extra
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | compare (q:CrossSumChoose.Phase) | dispatch (keep:Bool) | retire | copy (q:CompactCopy.Phase) | done (keep:Bool)
deriving DecidableEq,Repr
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def layout:Layout CrossSumChoose.Alphabet Alphabet:=⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def copySlot:CompactCopy.Bank→Bank
  | .source=>.inr .current | .out=>.inr .best | .work=>.inr .work
def copyLayout:Layout CompactCopy.Alphabet Alphabet:=
  ⟨⟨copySlot,by intro i j h;cases i <;> cases j <;> simp_all [copySlot]⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .compare q=>relocate layout .compare (fun r=>.dispatch (r.getD false)) (CrossSumChoose.machine q)
  | .dispatch keep=>.goto fun _=>if keep then .done true else .retire
  | .retire=>.pop (.inr .best) (fun _ x=>x) (.goto fun r=>if r.isSome then .retire else .copy .take)
  | .copy q=>relocate copyLayout .copy (fun _=>.done false) (CompactCopy.machine q)
  | .done keep=>.load (fun _=>some keep) .halt
def owners (s:CrossSumChoose.Bank→List Bool) (cur best:List Bool):Bank→List Bool
  | .inl k=>s k
  | .inr .current=>cur
  | .inr .best=>best
  | .inr .work=>[]
def cfg (p:Option Phase) (r:Reg) (s:CrossSumChoose.Bank→List Bool) (cur best:List Bool):Cfg:=⟨p,r,owners s cur best⟩
def input (w newP newN oldP oldN cur best:ℕ):Cfg:=
  cfg (some (.compare (.compare (.copy .a (.read false))))) none
    (CrossSumChoose.input w newP newN oldP oldN).stk (RowLookup.tokens cur) (RowLookup.tokens best)
theorem compare_run (w newP newN oldP oldN cur best:ℕ)
    (h₁:newP+oldN<2^w) (h₂:oldP+newN<2^w):
    let keep:=decide (newP+oldN≤oldP+newN)
    ∃ t≤38*w+44,Ticks (TM2.step machine) t
      (input w newP newN oldP oldN cur best)
      (cfg (some (.dispatch keep)) (some keep) (CrossSumChoose.terminalOwners w newP newN oldP oldN keep)
        (RowLookup.tokens cur) (RowLookup.tokens best)):=by
  dsimp only
  let k:=decide (newP+oldN≤oldP+newN)
  obtain ⟨t,ht,hc⟩:=CrossSumChoose.encoded_choose_halt w newP newN oldP oldN h₁ h₂
  have hb:Related layout .compare (fun r=>.dispatch (r.getD false))
      (CrossSumChoose.input w newP newN oldP oldN) (input w newP newN oldP oldN cur best):=by
    refine ⟨rfl,rfl,?_⟩;funext j
    change ((CrossSumChoose.input w newP newN oldP oldN).stk j).map id=_
    simp
  obtain ⟨z,hz,hr,hf⟩:=relocate_run layout .compare (fun r=>.dispatch (r.getD false)) CrossSumChoose.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some (.dispatch k)) (some k) (CrossSumChoose.terminalOwners w newP newN oldP oldN k) (RowLookup.tokens cur) (RowLookup.tokens best):=by
    rcases z with ⟨p,v,st⟩
    obtain ⟨hp,hv,hpr⟩:=hr
    change p=some (.dispatch k) at hp;change v=some k at hv
    subst p;subst v;congr 1;funext j
    cases j with
    | inl j=>have hh:=congrFun hpr j
             change (st (.inl j)).map id=CrossSumChoose.terminalOwners w newP newN oldP oldN k j at hh
             simpa [owners] using hh
    | inr j=>have hh:=hf (.inr j) (by intro i;simp [layout]);cases j <;> exact hh
  exact ⟨t,ht,he ▸ hz⟩

theorem retire_run (s:CrossSumChoose.Bank→List Bool) (cur best:List Bool) (r:Reg):
    Ticks (TM2.step machine) (best.length+1) (cfg (some .retire) r s cur best)
      (cfg (some (.copy .take)) none s cur []):=by
  induction best generalizing r with
  | nil=>apply ticks_one;simp [TM2.step,TM2.stepAux,machine,cfg,owners]
  | cons x xs ih=>
    have h:TM2.step machine (cfg (some .retire) r s cur (x::xs))=
      some (cfg (some .retire) (some x) s cur xs):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners]
      funext k;cases k with
      | inl k=>rfl
      | inr k=>cases k <;> rfl
    exact Ticks.cons h (ih (some x))

theorem copy_run (s:CrossSumChoose.Bank→List Bool) (cur:List Bool):
    Ticks (TM2.step machine) (2*cur.length+3) (cfg (some (.copy .take)) none s cur [])
      (cfg (some (.done false)) none s cur cur):=by
  have hc:=CompactCopy.encoded_copy cur [] none
  simp only [List.append_nil] at hc
  have hb:Related copyLayout .copy (fun _=>.done false) (CompactCopy.cfg .take none cur [] [])
      (cfg (some (.copy .take)) none s cur []):=by
    refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,copyLayout,copySlot,cfg,owners,CompactCopy.cfg,CompactCopy.owners]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run copyLayout .copy (fun _=>.done false) CompactCopy.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some (.done false)) none s cur cur:=by
    rcases z with ⟨p,v,st⟩
    obtain ⟨hp,hv,hpr⟩:=hr
    change p=some (.done false) at hp;change v=none at hv
    subst p;subst v;congr 1;funext k
    cases k with
    | inl k=>exact hf (.inl k) (by intro j;cases j <;> simp [copyLayout,copySlot])
    | inr k=>cases k with
      | current=>have hh:=congrFun hpr CompactCopy.Bank.source;simpa [project,copyLayout,copySlot,CompactCopy.owners,owners] using hh
      | best=>have hh:=congrFun hpr CompactCopy.Bank.out;simpa [project,copyLayout,copySlot,CompactCopy.owners,owners] using hh
      | work=>have hh:=congrFun hpr CompactCopy.Bank.work;simpa [project,copyLayout,copySlot,CompactCopy.owners,owners] using hh
  exact he ▸ hz

theorem encoded (w newP newN oldP oldN cur best:ℕ)
    (h₁:newP+oldN<2^w) (h₂:oldP+newN<2^w):
    let keep:=decide (newP+oldN≤oldP+newN)
    ∃ t≤38*w+2*cur+best+50,Ticks (TM2.step machine) t
      (input w newP newN oldP oldN cur best)
      (cfg none (some keep) (CrossSumChoose.terminalOwners w newP newN oldP oldN keep)
        (RowLookup.tokens cur) (RowLookup.tokens (if keep then best else cur))):=by
  dsimp only
  obtain ⟨t,ht,hc⟩:=compare_run w newP newN oldP oldN cur best h₁ h₂
  let keep:=decide (newP+oldN≤oldP+newN)
  let s:=CrossSumChoose.terminalOwners w newP newN oldP oldN keep
  change Ticks (TM2.step machine) t _ (cfg (some (.dispatch keep)) (some keep) s (RowLookup.tokens cur) (RowLookup.tokens best)) at hc
  cases hk:keep with
  | true=>
    have h₁:TM2.step machine (cfg (some (.dispatch keep)) (some keep) s (RowLookup.tokens cur) (RowLookup.tokens best))=
      some (cfg (some (.done true)) (some keep) s (RowLookup.tokens cur) (RowLookup.tokens best)):=by rw [hk];rfl
    have h₂:TM2.step machine (cfg (some (.done true)) (some keep) s (RowLookup.tokens cur) (RowLookup.tokens best))=
      some (cfg none (some true) s (RowLookup.tokens cur) (RowLookup.tokens best)):=rfl
    change ∃ t≤38*w+2*cur+best+50,Ticks (TM2.step machine) t _ (cfg none (some keep) s (RowLookup.tokens cur) (RowLookup.tokens (if keep then best else cur)))
    rw [hk]
    exact ⟨_,by omega,ticks_join (ticks_join hc (ticks_one h₁)) (ticks_one h₂)⟩
  | false=>
    have h₁:TM2.step machine (cfg (some (.dispatch keep)) (some keep) s (RowLookup.tokens cur) (RowLookup.tokens best))=
      some (cfg (some .retire) (some keep) s (RowLookup.tokens cur) (RowLookup.tokens best)):=by rw [hk];rfl
    have h₂:=retire_run s (RowLookup.tokens cur) (RowLookup.tokens best) (some keep)
    have h₃:=copy_run s (RowLookup.tokens cur)
    have h₄:TM2.step machine (cfg (some (.done false)) none s (RowLookup.tokens cur) (RowLookup.tokens cur))=
      some (cfg none (some false) s (RowLookup.tokens cur) (RowLookup.tokens cur)):=rfl
    simp only [RowLookup.tokens,List.length_replicate] at h₂ h₃
    change ∃ t≤38*w+2*cur+best+50,Ticks (TM2.step machine) t _ (cfg none (some keep) s (RowLookup.tokens cur) (RowLookup.tokens (if keep then best else cur)))
    rw [hk]
    exact ⟨_,by omega,ticks_join (ticks_join (ticks_join (ticks_join hc (ticks_one h₁)) h₂) h₃) (ticks_one h₄)⟩
end SharpSparseBases.Algorithm.Binary.GridSelectRank
