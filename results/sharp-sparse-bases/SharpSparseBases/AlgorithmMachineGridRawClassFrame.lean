module
public import SharpSparseBases.AlgorithmMachineGridRawClassReady
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRawClassProvisionLink
open Turing ConditionalTM2 CountedStackCompiler StackLinker
theorem joined_frame {d:ℕ} (a:ClassRawQuery.Cfg (d+2)) (p:ClassRawQuery.Phase (d+2)) (ha:a.l=some p)
    (s:ClassRawQuery.Bank (d+2)→List Bool) (v:Reg) (n:ℕ)
    (hclass:Ticks (TM2.step ClassRawQuery.machine) n a ⟨none,v,s⟩)
    (b:GridProvisionJoin.Cfg d) (hb:b.l=some (provisionStart d)) (hv:b.var=none)
    (hd:b.stk (.prep .dense)=s denseOwner) (hi:b.stk (.prep .incidence)=s incidenceOwner)
    (c:GridProvisionJoin.Cfg d) (hl:c.l=none) (hz:c.var=none) (m:ℕ)
    (hgrid:Ticks (TM2.step (GridProvisionJoin.machine d)) m b c):
    ∃ out:Cfg d,Ticks (TM2.step (machine d)) (n+m+2) ⟨some (.classData p),a.var,owners a.stk b.stk⟩ out ∧ out.l=none ∧ out.var=none ∧
      project (provisionLayout d) out.stk=c.stk ∧
      (∀ k:ClassRawQuery.Bank (d+2),k≠denseOwner → k≠incidenceOwner → out.stk (.classData k)=s k):=by
  have hr:Related (classLayout d) Phase.classData (fun _=>.reset) a ⟨some (.classData p),a.var,owners a.stk b.stk⟩:=by
    refine ⟨by simp [Label,ha],rfl,?_⟩;funext k;change (a.stk k).map id=_;rw [List.map_id]
  obtain ⟨s0,h0,hp,hf⟩:=halt_to_next (classLayout d) Phase.classData (fun _=>.reset) ClassRawQuery.machine (machine d) (fun _=>rfl) hclass hr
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
  obtain ⟨s1,h1,hp1,hf1⟩:=halt_to_next (provisionLayout d) Phase.provision (fun _=>.done) (GridProvisionJoin.machine d) (machine d) (fun _=>rfl) hg hr1
  have h2:TM2.step (machine d) ⟨some .done,none,s1⟩=some ⟨none,none,s1⟩:=rfl
  have ht:=ticks_join (ticks_join (ticks_join h0 (ticks_one hreset)) h1) (ticks_one h2)
  refine ⟨⟨none,none,s1⟩,?_,rfl,rfl,hp1,?_⟩
  · convert ht using 1
    omega
  · intro k hd hi
    have hFrame:(∀ j,(Bank.classData k:Bank d)≠(provisionLayout d).slot j):=by
      intro j e;cases j with
      | grid j=>cases e
      | prep j=>cases j <;> first | exact hd (Bank.classData.inj e) | exact hi (Bank.classData.inj e) | cases e
    exact hf1 _ hFrame
end SharpSparseBases.Algorithm.Binary.GridRawClassProvisionLink
