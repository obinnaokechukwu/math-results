module
public import SharpSparseBases.AlgorithmMachineGridProvisionJoin
public import SharpSparseBases.AlgorithmMachineGridClassAlias
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridClassProvisionLink
open Turing ConditionalTM2 CountedStackCompiler StackLinker
inductive Bank (d:ℕ)| classData (k:ClassDense.Bank (d+2)) | provision (k:GridProvisionJoin.Bank d)
deriving DecidableEq,Fintype
inductive Phase (d:ℕ)| classData (p:ClassDense.Phase (d+2)) | reset | provision (p:GridProvisionJoin.Phase d) | done
abbrev Alphabet {d:ℕ} (_:Bank d):=Bool
abbrev Reg:=Option Bool
abbrev Stmt d:=TM2.Stmt (Alphabet (d:=d)) (Phase d) Reg
abbrev Cfg d:=TM2.Cfg (Alphabet (d:=d)) (Phase d) Reg
def denseOwner {d:ℕ}:ClassDense.Bank (d+2):=.scan .dense
def incidenceOwner {d:ℕ}:ClassDense.Bank (d+2):=.scan (.child (.eval (.static .incidence)))
def classLayout (d:ℕ):Layout (ClassDense.Alphabet (K:=d+2)) (Alphabet (d:=d)):=⟨⟨Bank.classData,fun _ _ h=>Bank.classData.inj h⟩,fun _=>Equiv.refl Bool⟩
def provisionSlot {d:ℕ}:GridProvisionJoin.Bank d→Bank d
 | .prep .dense=>.classData denseOwner
 | .prep .incidence=>.classData incidenceOwner
 | k=>.provision k
def unProvision {d:ℕ}:Bank d→GridProvisionJoin.Bank d
 | .classData (.scan .dense)=>.prep .dense
 | .classData (.scan (.child (.eval (.static .incidence))))=>.prep .incidence
 | .provision k=>k
 | _=>.prep .targets
theorem left_inverse {d:ℕ}:Function.LeftInverse (unProvision (d:=d)) provisionSlot:=by
  intro k;cases k with | prep j=>cases j <;> rfl | grid j=>rfl
def provisionLayout (d:ℕ):Layout (GridProvisionJoin.Alphabet (d:=d)) (Alphabet (d:=d)):=⟨⟨provisionSlot,left_inverse.injective⟩,fun _=>Equiv.refl Bool⟩
def provisionStart (d:ℕ):GridProvisionJoin.Phase d:=.prep (.axis (.select ⟨0,by omega⟩))
noncomputable def machine (d:ℕ):Phase d→Stmt d
 | .classData p=>relocate (classLayout d) Phase.classData (fun _=>.reset) (ClassDense.machine p)
 | .reset=>.load (fun _=>none) (.goto fun _=>.provision (provisionStart d))
 | .provision p=>relocate (provisionLayout d) Phase.provision (fun _=>.done) (GridProvisionJoin.machine d p)
 | .done=>.halt
def owners {d:ℕ} (s:ClassDense.Bank (d+2)→List Bool) (g:GridProvisionJoin.Bank d→List Bool):Bank d→List Bool
 | .classData k=>s k | .provision (.prep .dense) | .provision (.prep .incidence)=>[] | .provision k=>g k
theorem stack_calls (d:ℕ) (p:Phase d):stackCalls (machine d p)≤5:=by
  cases p with
  | classData p=>rw [machine,relocate_calls];exact Nat.le_trans (ClassDense.stack_calls p) (by decide)
  | provision p=>rw [machine,relocate_calls];exact GridProvisionJoin.stack_calls d p
  | reset | done=>simp [machine,stackCalls]
theorem joined {d:ℕ} (a:ClassDense.Cfg (d+2)) (p:ClassDense.Phase (d+2)) (ha:a.l=some p)
    (s:ClassDense.Bank (d+2)→List Bool) (v:Reg) (n:ℕ)
    (hclass:Ticks (TM2.step ClassDense.machine) n a ⟨none,v,s⟩)
    (b:GridProvisionJoin.Cfg d) (hb:b.l=some (provisionStart d)) (hv:b.var=none)
    (hd:b.stk (.prep .dense)=s denseOwner) (hi:b.stk (.prep .incidence)=s incidenceOwner)
    (c:GridProvisionJoin.Cfg d) (hl:c.l=none) (hz:c.var=none) (m:ℕ)
    (hgrid:Ticks (TM2.step (GridProvisionJoin.machine d)) m b c):
    ∃ out:Cfg d,Ticks (TM2.step (machine d)) (n+m+2) ⟨some (.classData p),a.var,owners a.stk b.stk⟩ out ∧ out.l=none ∧ out.var=none ∧
      project (provisionLayout d) out.stk=c.stk:=by
  have hr:Related (classLayout d) Phase.classData (fun _=>.reset) a ⟨some (.classData p),a.var,owners a.stk b.stk⟩:=by
    refine ⟨by simp [Label,ha],rfl,?_⟩;funext k;change (a.stk k).map id=_;rw [List.map_id]
  obtain ⟨s0,h0,hp,hf⟩:=halt_to_next (classLayout d) Phase.classData (fun _=>.reset) ClassDense.machine (machine d) (fun _=>rfl) hclass hr
  have he:s0=owners s b.stk:=by
    funext k;cases k with
    | classData j=>have hh:=congrFun hp j;change (s0 (.classData j)).map id=_ at hh;simpa [owners] using hh
    | provision j=>rw [hf _ (by intro k;cases k <;> simp [classLayout])];cases j with | prep j=>cases j <;> rfl | grid j=>rfl
  subst s0
  have hreset:TM2.step (machine d) ⟨some .reset,v,owners s b.stk⟩=some ⟨some (.provision (provisionStart d)),none,owners s b.stk⟩:=rfl
  have hview:project (provisionLayout d) (owners s b.stk)=b.stk:=by
    funext k;change ((owners s b.stk) (provisionSlot k)).map id=_;rw [List.map_id]
    cases k with
    | prep j=>cases j <;> first | rfl | exact hd.symm | exact hi.symm
    | grid j=>rfl
  have hr1:Related (provisionLayout d) (@Phase.provision d) (fun _=>.done) b ⟨some (.provision (provisionStart d)),none,owners s b.stk⟩:=⟨by simp [Label,hb],hv.symm,hview⟩
  have hc:c=⟨none,none,c.stk⟩:=by cases c;simp_all
  have hg:Ticks (TM2.step (GridProvisionJoin.machine d)) m b ⟨none,none,c.stk⟩:=by rw [←hc];exact hgrid
  obtain ⟨s1,h1,hp1,_⟩:=halt_to_next (provisionLayout d) Phase.provision (fun _=>.done) (GridProvisionJoin.machine d) (machine d) (fun _=>rfl) hg hr1
  have h2:TM2.step (machine d) ⟨some .done,none,s1⟩=some ⟨none,none,s1⟩:=rfl
  have ht:=ticks_join (ticks_join (ticks_join h0 (ticks_one hreset)) h1) (ticks_one h2)
  refine ⟨⟨none,none,s1⟩,?_,rfl,rfl,hp1⟩
  convert ht using 1
  omega
end SharpSparseBases.Algorithm.Binary.GridClassProvisionLink
