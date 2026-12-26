module
public import SharpSparseBases.AlgorithmMachineStaticFrameRefresh

/-! Create immutable refresh templates by paid copying of actual
populated scratch owners, with all child data kept unchanged. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.StaticTemplateCopy
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
variable {B:Type} [DecidableEq B] [Fintype B]
abbrev D (keep:B→Bool):=StaticFrameRefresh.D keep
abbrev Bank (keep:B→Bool):=StaticFrameRefresh.Bank keep
abbrev Alphabet (keep:B→Bool) (_:Bank keep):=Bool
abbrev Register:=Option Bool
inductive Phase (d:ℕ) | run (p:LocalRouteCopy.Phase d) | done deriving DecidableEq,Fintype,Inhabited
abbrev Cfg (keep:B→Bool):=TM2.Cfg (Alphabet keep) (Phase (D keep)) Register
abbrev Stmt (keep:B→Bool):=TM2.Stmt (Alphabet keep) (Phase (D keep)) Register
noncomputable def slot (keep:B→Bool):LocalRouteCopy.Bank (D keep) (D keep)→Bank keep
  | .source i=>.child (StaticFrameRefresh.slots keep i)
  | .dest i=>.source i
  | .work=>.work
omit [DecidableEq B] in
theorem slot_inj (keep:B→Bool):Function.Injective (slot keep):=by
  intro a b h
  cases a <;> cases b <;> simp_all [slot]
  exact (FiniteDrain.scratchSlots_inj keep) h
noncomputable def layout (keep:B→Bool):Layout (LocalRouteCopy.Alphabet (S:=D keep) (D:=D keep)) (Alphabet keep):=
  ⟨⟨slot keep,slot_inj keep⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine (keep:B→Bool):Phase (D keep)→Stmt keep
  | .run p=>relocate (layout keep) .run (fun _=>.done) (LocalRouteCopy.machine (id:Fin (D keep)→Fin (D keep)) p)
  | .done=>.halt
def cfg (keep:B→Bool) (p:Option (Phase (D keep))) (s:B→List Bool) (src:Fin (D keep)→List Bool):Cfg keep:=
  ⟨p,none,FiniteFanout.owners s src⟩
omit [DecidableEq B] in
theorem calls (keep:B→Bool) (p:Phase (D keep)):stackCalls (machine keep p)≤3:=by
  cases p with
  | run p=>rw [machine,relocate_calls];exact LocalRouteCopy.stack_calls _ p
  | done=>simp [machine,stackCalls]
theorem encoded (keep:B→Bool) (s:B→List Bool) (V:ℕ) (hD:0<D keep)
    (hV:∀ k,keep k=false→(s k).length≤V):
    ∃ n≤Fintype.card B*(2*V+4)+3,
      Ticks (TM2.step (machine keep)) n
        (cfg keep (some (.run (LocalRouteCopy.firstPhase (D keep)))) s (fun _=>[]))
        (cfg keep none s (StaticFrameRefresh.source keep s)):=by
  let src:=StaticFrameRefresh.source keep s
  have hsl:∀j,keep (StaticFrameRefresh.slots keep j)=false:=fun j=>(FiniteDrain.scratchSlots_exact keep _).mp ⟨j,rfl⟩
  have h:=LocalRouteCopy.encoded_from (id:Fin (D keep)→Fin (D keep)) ⟨0,hD⟩ src (fun _=>[]) none
  have he:(fun j:Fin (D keep)=>if (0:ℕ) ≤ j.val then src (id j)++[] else [])=src:=by simp
  rw [he] at h
  have hr:Related (layout keep) Phase.run (fun _=>.done)
    (LocalRouteCopy.cfg (some (.copy ⟨0,hD⟩ .take)) none src (fun _=>[]))
    (cfg keep (some (.run (LocalRouteCopy.firstPhase (D keep)))) s (fun _=>[])):=by
    refine ⟨?_,rfl,?_⟩
    · simp [LocalRouteCopy.firstPhase,hD,LocalRouteCopy.cfg,cfg,Label]
    · funext j;cases j with
      | source i=>change (s (StaticFrameRefresh.slots keep i)).map id=src i;simp [src,StaticFrameRefresh.source]
      | dest i=>rfl
      | work=>rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (layout keep) Phase.run (fun _=>.done)
    (LocalRouteCopy.machine id) (machine keep) (fun _=>rfl) h hr
  have e:u=FiniteFanout.owners s src:=by
    funext j;cases j with
    | child k=>
      by_cases hk:keep k=false
      · obtain ⟨i,rfl⟩:=(FiniteDrain.scratchSlots_exact keep k).mpr hk
        have hh:=congrFun hp (.source i)
        change (u (.child (StaticFrameRefresh.slots keep i))).map id=src i at hh
        rw [List.map_id] at hh
        exact hh
      · exact hf _ (by intro j e;cases j with
                       | source i=>exact hk ((FiniteFanout.Bank.child.inj e).symm ▸ hsl i)
                       | _=>cases e)
    | source i=>have hh:=congrFun hp (.dest i)
                change (u (.source i)).map id=src i at hh
                simpa [FiniteFanout.owners] using hh
    | work=>have hh:=congrFun hp LocalRouteCopy.Bank.work
            change (u .work).map id=[] at hh
            simpa [FiniteFanout.owners] using hh
  subst u
  have hlast:Ticks (TM2.step (machine keep)) 1 (cfg keep (some .done) s src) (cfg keep none s src):=ticks_one rfl
  have hbound:=LocalRoutedAtom.copy_price_bound ((id:Fin (D keep)→Fin (D keep))) ⟨0,hD⟩ src V
    (fun i=>hV _ (hsl i))
  have hd:=FiniteDrain.scratchSlots_count keep
  have hmul:=Nat.mul_le_mul_right (2*V+4) hd
  change D keep*(2*V+4)≤Fintype.card B*(2*V+4) at hmul
  simp only [Nat.sub_zero] at hbound
  refine ⟨LocalRouteCopy.priceFrom id ⟨0,hD⟩ src+1,?_,ticks_join hu hlast⟩
  omega
end SharpSparseBases.Algorithm.Binary.StaticTemplateCopy
