module
public import SharpSparseBases.AlgorithmMachineSampleGroupAttemptLayout
public import SharpSparseBases.AlgorithmMachineSampleClassParkTape
public import SharpSparseBases.AlgorithmMachineWeightedGroupProvisionRearm
public import SharpSparseBases.AlgorithmMachineFiniteDrainExcept
public import SharpSparseBases.AlgorithmMachineGridNumericFinite
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleGroupAttempt
open Turing Turing.TM2to1 StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedTapeShuttle (TapeCfg)
noncomputable section
def calls (d:ℕ):ℕ:=max 6 (GridNumericGuard.calls d)
theorem stack_calls (d:ℕ) (p:Phase d):stackCalls (machine d p)≤calls d:=by
  cases p with
  | cls p=>rw [machine,relocate_calls];exact (SampleClassPark.stack_calls d p).trans (by unfold calls;omega)
  | mult p=>rw [machine,relocate_calls];exact (SampleMultiplicity.stack_calls p).trans (by unfold calls;omega)
  | shape p=>rw [machine,relocate_calls];exact (SampleShapeWords.stack_calls p).trans (by unfold calls;omega)
  | restricted p=>rw [machine,relocate_calls];exact (SampleRestrictedIncidence.stack_calls p).trans (by unfold calls;omega)
  | numeric p=>rw [machine,relocate_calls];exact (GridNumericGuard.stack_calls p).trans (le_max_right ..)
  | group p=>rw [machine,relocate_calls];exact (WeightedGroupProvision.stack_calls d (a d) _ p).trans (le_max_left ..)
  | clear p=>rw [machine,relocate_calls];exact (FiniteDrain.stack_calls _ p).trans (by unfold calls;omega)
  | classGuard | quotaGuard | done=>simp [machine,stackCalls,calls]
theorem identity_project {d:ℕ} (s:Bank d→List Bool):project (identityLayout d) s=s:=by
  funext k;change (s k).map id=_;simp
theorem initial_scratch_zero {d:ℕ} (src:Source d→List Bool) (old:List Bool) (k:Bank d) (hk:keep k=false):
    ((input src old).stk k).length≤0:=by
  cases k <;> simp_all [keep,input,owners]
def clearClock (d n:ℕ):ℕ:=n+Fintype.card (Bank d)*(n*calls d+1)+2
theorem finish_clear {d:ℕ} (src:Source d→List Bool) (old new:List Bool) (s:Bank d→List Bool) (n:ℕ)
    (h:Ticks (TM2.step (machine d)) n (input src old) ⟨some (clearStart d),none,s⟩)
    (hProtected:∀j,s (.source j)=src j) (hQueue:s .queue=new):
    ∃ t≤clearClock d n,Ticks (TM2.step (machine d)) t (input src old) ⟨none,none,owners src new⟩:=by
  obtain ⟨m,hm,z,hz,hl,hv,hk⟩:=FiniteDrain.actual_clear_after_except (@keep d)
    (machine d) _ _ n 0 (calls d) h (initial_scratch_zero src old) (stack_calls d)
  have hget:z.stk=owners src new:=by
    funext k
    rw [hk]
    cases k <;> simp [keep,owners,hProtected,hQueue]
  have he:z=⟨none,none,owners src new⟩:=by cases z;simp_all
  rw [he] at hz
  have hrel:Related (identityLayout d) Phase.clear (fun _=>.done)
      (FiniteDrain.cfg (some (FiniteDrain.start (K d))) none s) ⟨some (clearStart d),none,s⟩:=⟨rfl,rfl,identity_project s⟩
  obtain ⟨w,ht,hp,hf⟩:=halt_to_next (identityLayout d) Phase.clear (fun _=>.done)
    (FiniteDrain.machine (FiniteDrain.scratchSlots (@keep d))) (machine d) (fun _=>rfl) hz hrel
  rw [identity_project] at hp
  subst w
  have hend:TM2.step (machine d) ⟨some .done,none,owners src new⟩=some ⟨none,none,owners src new⟩:=rfl
  refine ⟨n+m+1,?_,ticks_join (ticks_join h ht) (ticks_one hend)⟩
  unfold clearClock
  simp only [Nat.zero_add] at hm
  omega
theorem clearClock_mono (d:ℕ) {n m:ℕ} (h:n≤m):clearClock d n≤clearClock d m:=by unfold clearClock;gcongr
namespace Phase
deriving instance Fintype for SampleGroupAttempt.Phase
end Phase
instance {d:ℕ}:Inhabited (Phase d):=⟨.done⟩
private theorem stmt_support {d:ℕ} (q:Stmt d):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (d:ℕ):∃ S,TM1.Supports (tr (machine d)) S:=by
  have h:TM2.Supports (machine d) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
def tapeClock (d L T:ℕ):ℕ:=T*(1+calls d*(2*(L+T*calls d)+3))
theorem ordinary_run {d:ℕ} (x y:Cfg d) (n L T:ℕ)
    (h:Ticks (TM2.step (machine d)) n x y) (hn:n≤T) (hL:Bounded x.stk L):
    ∃ z:TapeCfg Alphabet (Phase d) (Option Bool),∃ t≤tapeClock d L T,TrCfg y z ∧
      Ticks (TM1.step (tr (machine d))) t (packedTape L x) z:=by
  obtain ⟨z,t,ht,hcfg,htrace⟩:=translate_run (machine d) h (packedTape_related _ _ hL) _ (calls d) hL (stack_calls d)
  refine ⟨z,t,ht.trans ?_,hcfg,htrace⟩
  unfold tapeClock
  gcongr
theorem input_bound {d:ℕ} (src:Source d→List Bool) (old:List Bool) (L:ℕ)
    (hS:∀ j,(src j).length≤L) (hO:old.length≤L):
    Bounded (input src old).stk L:=by
  intro j;cases j <;> simp [input,owners,hS,hO]
end
end SharpSparseBases.Algorithm.Binary.SampleGroupAttempt
