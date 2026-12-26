module
public import SharpSparseBases.AlgorithmMachineWeightedGroupProvisionLayout
public import SharpSparseBases.AlgorithmMachineWeightedGroupTape
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedGroupProvision
open Turing Turing.TM2to1 StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedTapeShuttle (TapeCfg)
noncomputable section
theorem stack_calls (d a:ℕ) (ha:0<a) (p:Phase d a):stackCalls (machine d a ha p)≤6:=by
  cases p with
  | copy p=>rw [machine,relocate_calls];exact (MappedRouteCopy.stack_calls _ _ p).trans (by decide)
  | seed=>simp [machine,stackCalls]
  | run p=>rw [machine,relocate_calls];exact WeightedGroup.stack_calls d a ha p
  | clear p=>rw [machine,relocate_calls];exact (FiniteDrain.stack_calls _ p).trans (by decide)
  | done=>simp [machine,stackCalls]
theorem group_project {d a:ℕ} (src:Source d→List Bool) (s:WeightedGroup.Bank d a→List Bool):
    project (groupLayout d a) (owners src s)=s:=by
  funext k;change (s k).map id=_;simp
theorem group_frame {d a:ℕ} (src:Source d→List Bool) (s z:WeightedGroup.Bank d a→List Bool)
    (v:Bank d a→List Bool) (hv:project (groupLayout d a) v=z)
    (hf:∀j,(∀k,j≠(groupLayout d a).slot k)→v j=owners src s j):
    v=owners src z:=by
  funext j
  cases j with
  | group k=>have hh:=congrFun hv k;change (v (.group k)).map id=z k at hh;simpa [owners] using hh
  | source k=>exact hf _ (by intro j; simp [groupLayout])
  | work=>exact hf _ (by intro j; simp [groupLayout])
theorem run_clear {d a:ℕ} (ha:0<a) (src:Source d→List Bool) (p:WeightedGroup.Phase d a)
    (s z:WeightedGroup.Bank d a→List Bool) (v r:Option Bool) (n L:ℕ)
    (h:Ticks (TM2.step (WeightedGroup.machine d a ha)) n ⟨some p,v,s⟩ ⟨none,r,z⟩)
    (hL:Bounded s L):
    ∃ t≤n+Fintype.card (WeightedGroup.Bank d a)*(L+6*n+1)+2,
      Ticks (TM2.step (machine d a ha)) t
        ⟨some (.run p),v,owners src s⟩ ⟨none,none,owners src (parked (z queue))⟩:=by
  have hr:Related (groupLayout d a) Phase.run (fun _=>.clear (FiniteDrain.start (K d a)))
      (⟨some p,v,s⟩:WeightedGroup.Cfg d a) ⟨some (.run p),v,owners src s⟩:=⟨rfl,rfl,group_project src s⟩
  obtain ⟨u,hu,hget,hframe⟩:=halt_to_next (groupLayout d a) Phase.run
    (fun _=>.clear (FiniteDrain.start (K d a))) (WeightedGroup.machine d a ha) (machine d a ha) (fun _=>rfl) h hr
  have he:=group_frame src s z u hget hframe
  subst u
  obtain ⟨m,hm,out,hclear,hl,hv,hk⟩:=FiniteDrain.actual_clear_after (@keep d a)
    (WeightedGroup.machine d a ha) _ _ n L 6 h hL (WeightedGroup.stack_calls d a ha)
  have hout:out.stk=parked (z queue):=by
    funext k
    rw [hk]
    by_cases hq:k=queue
    · subst k;simp [keep,parked]
    · simp [keep,parked,hq]
  have hoe:out=⟨none,none,parked (z queue)⟩:=by cases out;simp_all
  rw [hoe] at hclear
  have hrc:Related (groupLayout d a) (Phase.clear (a:=a)) (fun _=>.done)
      (FiniteDrain.cfg (some (FiniteDrain.start (K d a))) r z)
      ⟨some (.clear (FiniteDrain.start (K d a))),r,owners src z⟩:=⟨rfl,rfl,group_project src z⟩
  obtain ⟨w,hw,hp,hf⟩:=halt_to_next (groupLayout d a) Phase.clear (fun _=>.done)
    (FiniteDrain.machine (FiniteDrain.scratchSlots (@keep d a))) (machine d a ha) (fun _=>rfl) hclear hrc
  have hwe:=group_frame src z (parked (z queue)) w hp hf
  subst w
  have hend:TM2.step (machine d a ha) ⟨some .done,none,owners src (parked (z queue))⟩=
      some ⟨none,none,owners src (parked (z queue))⟩:=rfl
  exact ⟨n+m+1,by rw [Nat.mul_comm 6 n];omega,ticks_join (ticks_join hu hw) (ticks_one hend)⟩
namespace Phase
deriving instance Fintype for WeightedGroupProvision.Phase
end Phase
instance {d a:ℕ}:Inhabited (Phase d a):=⟨.done⟩
private theorem stmt_support {d a:ℕ} (q:Stmt d a):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (d a:ℕ) (ha:0<a):∃ S,TM1.Supports (tr (machine d a ha)) S:=by
  have h:TM2.Supports (machine d a ha) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
def tapeClock (L T:ℕ):ℕ:=T*(1+6*(2*(L+6*T)+3))
theorem ordinary_run {d a:ℕ} (ha:0<a) (x y:Cfg d a) (n L T:ℕ)
    (h:Ticks (TM2.step (machine d a ha)) n x y) (hn:n≤T) (hL:Bounded x.stk L):
    ∃ z:TapeCfg Alphabet (Phase d a) (Option Bool),∃ t≤tapeClock L T,TrCfg y z ∧
      Ticks (TM1.step (tr (machine d a ha))) t (packedTape L x) z:=by
  obtain ⟨z,t,ht,hcfg,htrace⟩:=translate_run (machine d a ha) h (packedTape_related _ _ hL) _ 6 hL (stack_calls d a ha)
  refine ⟨z,t,ht.trans ?_,hcfg,htrace⟩
  unfold tapeClock
  exact Nat.mul_le_mul hn (by omega)
def clearClock (d a L T:ℕ):ℕ:=T+Fintype.card (WeightedGroup.Bank d a)*(L+6*T+1)+2
theorem clearClock_mono {d a L T L' T':ℕ} (hL:L≤L') (hT:T≤T'):
    clearClock d a L T≤clearClock d a L' T':=by unfold clearClock;gcongr
theorem input_bound {d a:ℕ} (src:Source d→List Bool) (out:List Bool) (L:ℕ)
    (hS:∀j,(src j).length≤L) (ho:out.length≤L):
    Bounded (input (a:=a) src out).stk L:=by
  intro k;cases k with
  | source j=>exact hS j
  | group j=>simp only [input,owners,parked];split <;> simp_all
  | work=>simp [input,owners]
end
end SharpSparseBases.Algorithm.Binary.WeightedGroupProvision
