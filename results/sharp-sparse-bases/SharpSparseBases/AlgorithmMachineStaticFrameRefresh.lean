module
public import SharpSparseBases.AlgorithmMachineFiniteDrainExcept
public import SharpSparseBases.AlgorithmMachineFiniteFanout
public import SharpSparseBases.AlgorithmMachineLocalAtomPrice

/-! Paid reusable finite frame refresh. A fixed immutable template
owner for each nonpersistent bank is physically retained, not a
per-round oracle. Drain every scratch bank, then paid fanout of the
literal same retained template into those banks. Protected banks
remain exactly unchanged. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.StaticFrameRefresh
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
variable {B:Type} [DecidableEq B] [Fintype B]
abbrev D (keep:B→Bool):=Fintype.card (FiniteDrain.Scratch keep)
abbrev Bank (keep:B→Bool):=FiniteFanout.Bank B (D keep)
abbrev Alphabet (keep:B→Bool) (_:Bank keep):=Bool
abbrev Register:=Option Bool
inductive Phase (D:ℕ) | drain (p:FiniteDrain.Phase D) | fan (p:FiniteFanout.Phase D) | done
  deriving DecidableEq,Fintype,Inhabited
abbrev Cfg (keep:B→Bool):=TM2.Cfg (Alphabet keep) (Phase (D keep)) Register
abbrev Stmt (keep:B→Bool):=TM2.Stmt (Alphabet keep) (Phase (D keep)) Register
noncomputable def slots (keep:B→Bool):Fin (D keep)→B:=FiniteDrain.scratchSlots keep
noncomputable def drainLayout (keep:B→Bool):Layout (@FiniteDrain.Alphabet B) (Alphabet keep):=
  ⟨⟨FiniteFanout.Bank.child,fun _ _ h=>FiniteFanout.Bank.child.inj h⟩,fun _=>Equiv.refl Bool⟩
def fanLayout (keep:B→Bool):Layout (FiniteFanout.Alphabet (B:=B) (S:=D keep)) (Alphabet keep):=
  ⟨(Equiv.refl _).toEmbedding,fun _=>Equiv.refl Bool⟩
noncomputable def fanMachine (keep:B→Bool):=FiniteFanout.machine (slots keep) (FiniteDrain.scratchSlots_inj keep) (id:Fin (D keep)→Fin (D keep))
noncomputable def machine (keep:B→Bool):Phase (D keep)→Stmt keep
  | .drain p=>relocate (drainLayout keep) Phase.drain (fun _=>.fan (.run (LocalRouteCopy.firstPhase (D keep)))) (FiniteDrain.machine (slots keep) p)
  | .fan p=>relocate (fanLayout keep) Phase.fan (fun _=>.done) (fanMachine keep p)
  | .done=>.halt
def cfg (keep:B→Bool) (p:Option (Phase (D keep))) (s:B→List Bool) (src:Fin (D keep)→List Bool):Cfg keep:=
  ⟨p,none,FiniteFanout.owners s src⟩
noncomputable def source (keep:B→Bool) (template:B→List Bool):Fin (D keep)→List Bool:=fun i=>template (slots keep i)
def cleared (keep:B→Bool) (s:B→List Bool):B→List Bool:=fun k=>if keep k then s k else []
def refreshed (keep:B→Bool) (s template:B→List Bool):B→List Bool:=fun k=>if keep k then s k else template k
omit [DecidableEq B] in
theorem calls (keep:B→Bool) (p:Phase (D keep)):stackCalls (machine keep p)≤3:=by
  cases p with
  | drain p=>rw [machine,relocate_calls];exact (FiniteDrain.stack_calls _ p).trans (by decide)
  | fan p=>rw [machine,relocate_calls];exact FiniteFanout.calls _ _ _ p
  | _=>simp [machine,stackCalls]
theorem drain_stage (keep:B→Bool) (s template:B→List Bool) (U:ℕ)
    (hU:∀k,keep k=false→(s k).length≤U):
    ∃ n≤Fintype.card B*(U+1)+1,Ticks (TM2.step (machine keep)) n
      (cfg keep (some (.drain (FiniteDrain.start (D keep)))) s (source keep template))
      (cfg keep (some (.fan (.run (LocalRouteCopy.firstPhase (D keep))))) (cleared keep s) (source keep template)):=by
  obtain ⟨n,hn,z,h,hz,hv,hs⟩:=FiniteDrain.actual_clear_except keep s none U hU
  have he:z=FiniteDrain.cfg none none (cleared keep s):=by
    cases z
    congr
    funext j;exact hs j
  rw [he] at h
  have hr:Related (drainLayout keep) Phase.drain (fun _=>.fan (.run (LocalRouteCopy.firstPhase (D keep))))
      (FiniteDrain.cfg (some (FiniteDrain.start (D keep))) none s)
      (cfg keep (some (.drain (FiniteDrain.start (D keep)))) s (source keep template)):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change (s j).map id=s j;simp
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (drainLayout keep) Phase.drain (fun _=>.fan (.run (LocalRouteCopy.firstPhase (D keep))))
    (FiniteDrain.machine (slots keep)) (machine keep) (fun _=>rfl) h hr
  have e:u=FiniteFanout.owners (cleared keep s) (source keep template):=by
    funext j;cases j with
    | child j=>have hh:=congrFun hp j
               change (u (.child j)).map id=cleared keep s j at hh
               simpa [FiniteFanout.owners] using hh
    | _=>exact hf _ (by intro k e;cases e)
  subst u;exact ⟨n,hn,hu⟩
theorem fan_stage (keep:B→Bool) (s template:B→List Bool) (hD:0<D keep) (V:ℕ)
    (hV:∀k,keep k=false→(template k).length≤V):
    ∃ n≤Fintype.card B*(2*V+4)+3,Ticks (TM2.step (machine keep)) n
      (cfg keep (some (.fan (.run (LocalRouteCopy.firstPhase (D keep))))) (cleared keep s) (source keep template))
      (cfg keep none (refreshed keep s template) (source keep template)):=by
  let src:=source keep template
  let sl:=slots keep
  have hsl:∀j,keep (sl j)=false:=fun j=>(FiniteDrain.scratchSlots_exact keep _).mp ⟨j,rfl⟩
  obtain ⟨z,h,hz,hv,hchild,hframe,hsrc,hw⟩:=FiniteFanout.encoded_active sl (FiniteDrain.scratchSlots_inj keep)
    (id:Fin (D keep)→Fin (D keep)) (cleared keep s) src hD (fun j=>by simp [cleared,hsl j])
  have hchild' (j:B):z.stk (.child j)=refreshed keep s template j:=by
    cases hj:keep j
    · obtain ⟨i,rfl⟩:=(FiniteDrain.scratchSlots_exact keep j).mpr hj
      simp only [refreshed,hj,Bool.false_eq_true,ite_false]
      exact hchild i
    · rw [hframe j (by intro i e;have he:=hsl i;rw [←e,hj] at he;cases he)]
      simp [cleared,refreshed,hj]
  have hfinal:z=⟨some .done,none,FiniteFanout.owners (refreshed keep s template) src⟩:=by
    cases z
    congr
    funext j;cases j <;> first | exact hchild' _ | exact hsrc _ | exact hw
  rw [hfinal] at h
  have hhalt:Ticks (TM2.step (fanMachine keep)) 1 ⟨some .done,none,FiniteFanout.owners (refreshed keep s template) src⟩
    ⟨none,none,FiniteFanout.owners (refreshed keep s template) src⟩:=ticks_one rfl
  have hh:=ticks_join h hhalt
  have hr:Related (fanLayout keep) Phase.fan (fun _=>.done)
    (FiniteFanout.cfg (some (.run (LocalRouteCopy.firstPhase (D keep)))) none (cleared keep s) src)
    (cfg keep (some (.fan (.run (LocalRouteCopy.firstPhase (D keep))))) (cleared keep s) src):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change (FiniteFanout.owners (cleared keep s) src j).map id=_;simp [FiniteFanout.cfg]
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (fanLayout keep) Phase.fan (fun _=>.done) (fanMachine keep) (machine keep) (fun _=>rfl) hh hr
  have e:u=FiniteFanout.owners (refreshed keep s template) src:=by
    funext j;have h:=congrFun hp j
    change (u j).map id=FiniteFanout.owners (refreshed keep s template) src j at h
    simpa using h
  subst u
  have hlast:Ticks (TM2.step (machine keep)) 1
    (cfg keep (some .done) (refreshed keep s template) src)
    (cfg keep none (refreshed keep s template) src):=ticks_one rfl
  have hbound:=LocalRoutedAtom.copy_price_bound ((id:Fin (D keep)→Fin (D keep))) ⟨0,hD⟩ src V
      (fun i=>hV _ (hsl i))
  
  have hd:=FiniteDrain.scratchSlots_count keep
  refine ⟨LocalRouteCopy.priceFrom id ⟨0,hD⟩ src+1+1,?_,ticks_join hu hlast⟩
  have hmul:=Nat.mul_le_mul_right (2*V+4) hd
  change D keep*(2*V+4)≤Fintype.card B*(2*V+4) at hmul
  simp only [Nat.sub_zero] at hbound
  omega
theorem encoded (keep:B→Bool) (s template:B→List Bool) (U V:ℕ) (hD:0<D keep)
    (hU:∀k,keep k=false→(s k).length≤U) (hV:∀k,keep k=false→(template k).length≤V):
    ∃ n≤Fintype.card B*(U+1)+1+(Fintype.card B*(2*V+4)+3),
      Ticks (TM2.step (machine keep)) n
        (cfg keep (some (.drain (FiniteDrain.start (D keep)))) s (source keep template))
        (cfg keep none (refreshed keep s template) (source keep template)):=by
  obtain ⟨n,hn,h1⟩:=drain_stage keep s template U hU
  obtain ⟨m,hm,h2⟩:=fan_stage keep s template hD V hV
  exact ⟨n+m,by omega,ticks_join h1 h2⟩
end SharpSparseBases.Algorithm.Binary.StaticFrameRefresh
