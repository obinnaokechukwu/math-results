module
public import SharpSparseBases.AlgorithmMachineGridSourceMasterFrame
public import SharpSparseBases.AlgorithmMachineGridDynamicAllTape
public import SharpSparseBases.AlgorithmMachineGridGlobalCycleFits
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
noncomputable section
namespace GridSharedMaster
def phaseCode {n:ℕ} {Q:Fin n→Type}:Phase Q→(Sigma Q×Bool)⊕Bool
  | .run i p q=>.inl (⟨i,q⟩,p)
  | .done p=>.inr p
theorem phaseCode_inj {n:ℕ} {Q:Fin n→Type}:Function.Injective (phaseCode (Q:=Q)):=by
  intro a b h
  cases a <;> cases b <;> simp_all [phaseCode]
instance {n:ℕ} {Q:Fin n→Type} [∀i,Fintype (Q i)]:Finite (Phase Q):=Finite.of_injective phaseCode phaseCode_inj
instance {n:ℕ} {Q:Fin n→Type} [∀i,Fintype (Q i)]:Fintype (Phase Q):=Fintype.ofFinite _
end GridSharedMaster
namespace GridSourceMaster
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler StackLinker GridDynamicOwners GridJobs GridLocalPlan GridOnline GridSharedScore GridJobIteration
open CountedTapeShuttle (TapeCfg)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
instance bankFintype (d a:ℕ) (i:Fin (d+2)):Fintype (Banks d a i):=by
  induction i using Fin.cases with
  | zero=>change Fintype (RawBank d);infer_instance
  | succ i=>induction i using Fin.cases with
    | zero=>change Fintype (WithinBank d);infer_instance
    | succ i=>change Fintype (CrossBank d a);infer_instance
instance phaseFintype (d a:ℕ) (i:Fin (d+2)):Fintype (Phases d a i):=by
  induction i using Fin.cases with
  | zero=>change Fintype (RP d a);infer_instance
  | succ i=>induction i using Fin.cases with
    | zero=>change Fintype (WP d a);infer_instance
    | succ i=>change Fintype (CP d a i);infer_instance
instance {d a:ℕ}:Inhabited (Phase d a):=⟨.done false⟩
abbrev Alphabet {d a:ℕ} (_:Bank d a):Type:=Bool
abbrev Reg:=GridSharedMaster.Reg
abbrev Cfg (d a:ℕ):=TM2.Cfg (Alphabet (d:=d) (a:=a)) (Phase d a) Reg
abbrev Stmt (d a:ℕ):=TM2.Stmt (Alphabet (d:=d) (a:=a)) (Phase d a) Reg
theorem children_calls (d a:ℕ) (ha:0<a) (i:Fin (d+2)) (q:Phases d a i):stackCalls (children d a ha i q)≤4:=by
  induction i using Fin.cases with
  | zero=>
    change stackCalls (rawMachine (a:=a) (raw0 d) q)≤4
    exact GridJobIteration.stack_calls _ _ _ _ _ _ _
  | succ i=>induction i using Fin.cases with
    | zero=>
      change stackCalls (withinMachine (a:=a) (within0 d) q)≤4
      exact GridDynamicGeomLoop.stack_calls _ _ _ _ within_geom_calls _ _ _ _ _ _
    | succ i=>
      change stackCalls (crossMachine i ha (cross0 (a:=a) i) q)≤4
      exact GridDynamicCrossLoop.stack_calls _ _ _ _
theorem stack_calls (d a:ℕ) (ha:0<a) (p:Phase d a):stackCalls (machine d a ha p)≤4:=by
  unfold machine GridSharedMaster.machine
  cases p with
  | run i b q=>
    simp only
    split
    · simp [stackCalls]
    · rw [relocate_calls];exact children_calls d a ha i q
  | done=>simp [stackCalls]
private theorem stmt_support {d a:ℕ} (p:Stmt d a):TM2.SupportsStmt Finset.univ p:=by
  induction p with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (d a:ℕ) (ha:0<a):∃ S,TM1.Supports (tr (machine d a ha)) S:=by
  have h:TM2.Supports (machine d a ha) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
theorem ordinary_run {d a:ℕ} (ha:0<a) (x y:Cfg d a) (n L T:ℕ)
    (h:Ticks (TM2.step (machine d a ha)) n x y) (hn:n≤T) (hB:Bounded x.stk L):
    ∃ z:TapeCfg Alphabet (Phase d a) Reg,∃ t≤tapeClock L T,TrCfg y z ∧
      Ticks (TM1.step (tr (machine d a ha))) t (packedTape L x) z:=by
  obtain ⟨z,t,ht,hrel,htrace⟩:=translate_run _ h (packedTape_related _ _ hB) _ 4 hB (stack_calls d a ha)
  refine ⟨z,t,ht.trans ?_,hrel,htrace⟩
  unfold tapeClock
  rw [Nat.mul_comm n 4]
  gcongr
def pairCard (J d:ℕ):ℕ:=Fintype.card {p:Fin J×Fin J×Fin d // p.1≠p.2.1}
def rawStageP (d a U w:ℕ):ℕ:=U^(1+1*(d+1))*cycleP d a 1 (pairCard 1 d) (1+1*(d+1)) U (frameP d U w) w+1
def withinStageP (d a U w:ℕ):ℕ:=U^(1+2*(d+1))*(cycleP d a 2 (pairCard 2 d) (1+2*(d+1)) U (frameP d U w) w+d*(8*U+12)+4*U+10)+1
def crossStageP (d a U w:ℕ):ℕ:=U^(2+a*(d+(d+1)))*(cycleP d a (a*2) (pairCard (a*2) d) (2+a*(d+(d+1))) U (frameP d U w) w+
    Fintype.card (allDistinctPair (a*2))*(4*U+5)+4*U+2*w+13)+1
def stageP (d a U w:ℕ):ℕ:=rawStageP d a U w+withinStageP d a U w+crossStageP d a U w
def masterClockP (d a U w:ℕ):ℕ:=(d+2)*(stageP d a U w+1)+1
theorem shared_bound {d:ℕ} (w B RT:ℕ) (s:State) (rad:Fin (K d)→ℕ) (data:List Bool) (support:Fin d→List ℕ) (p:Bool) (V:ℕ)
    (hw:w≤V) (hrad:∀i,rad i≤V) (hdata:data.length≤V) (hs:∀i,(UnaryRecordLookup.wire (support i)).length≤V):
    Bounded (sharedWords w B RT s rad data support p) V:=by
  intro k
  cases k with
  | radix i=>simpa [sharedWords,RowLookup.tokens] using hrad i
  | support i=>exact hs i
  | data=>exact hdata
  | ledger b c=>cases b <;> cases p <;> cases c <;> simp [sharedWords,bits_length,hw]
  | _=>simp [sharedWords,bits_length,hw]
theorem initial_bound {d a:ℕ} (shared:Shared d→List Bool) (locals:∀i,Banks d a i→List Bool) (V:ℕ)
    (hshared:Bounded shared V) (hlocals:∀i,Bounded (locals i) V):
    Bounded (GridSharedMaster.initial shared locals) V:=by
  intro k;cases k with
  | inl j=>exact hshared j
  | inr j=>exact hlocals j.1 j.2
def stageClock (d a U w:ℕ) (i:Fin (d+2)):ℕ:=
  Fin.cases (rawStageP d a U w) (Fin.cases (withinStageP d a U w) (fun _=>crossStageP d a U w)) i
theorem stageClock_le (d a U w:ℕ) (i:Fin (d+2)):stageClock d a U w i≤stageP d a U w:=by
  induction i using Fin.cases with
  | zero=>change rawStageP d a U w≤stageP d a U w;unfold stageP;omega
  | succ i=>induction i using Fin.cases with
    | zero=>change withinStageP d a U w≤stageP d a U w;unfold stageP;omega
    | succ i=>change crossStageP d a U w≤stageP d a U w;unfold stageP;omega

theorem stage_frame_bound {d:ℕ} (b:Fin d→ℕ) (R N a:ℕ) (i:Fin (d+2))
    (w B RT:ℕ) (s:State) (rad:Fin (K d)→ℕ) (data:List Bool) (support:Fin d→List ℕ) (k V:ℕ)
    (hr:∀j,0<stageRadix b R N a i j) (hR:∀j,stageRadix b R N a i j≤V)
    (hw:w≤V) (hdata:data.length≤V) (hs:∀j,(UnaryRecordLookup.wire (support j)).length≤V) (hrad:∀j,rad j≤V):
    Bounded (stageFrame b R N a i w B RT s rad data support k false) V:=by
  induction i using Fin.cases with
  | zero=>
    exact initial_cycle_bound (J:=1) (P:=0) w B RT s rad data support (stageRadix b R N a 0) k V hr hR hw hdata hs hrad
  | succ i=>induction i using Fin.cases with
    | zero=>
      intro z;cases z with
      | inl j=>exact initial_cycle_bound (J:=2) (P:=0) w B RT s rad data support (stageRadix b R N a (0:Fin (d+1)).succ) k V hr hR hw hdata hs hrad j
      | inr j=>change (if (GridGeometryAlias.withinWhich j).isSome then [] else []).length≤V;split <;> exact Nat.zero_le _
    | succ i=>
      intro z;cases z with
      | inl z=>cases z with
        | inl j=>exact initial_cycle_bound (J:=a*2) (P:=0) w B RT s rad data support (stageRadix b R N a i.succ.succ) k V hr hR hw hdata hs hrad j
        | inr j=>change (if (GridGeometryAlias.crossWhich i j).isSome then [] else []).length≤V;split <;> exact Nat.zero_le _
      | inr j=>exact Nat.zero_le _

theorem master_initial_bound {d:ℕ} (b:Fin d→ℕ) (R N a w B RT:ℕ) (s:State) (rad:Fin (K d)→ℕ)
    (data:List Bool) (support:Fin d→List ℕ) (V:ℕ)
    (hr:∀i j,0<stageRadix b R N a i j) (hR:∀i j,stageRadix b R N a i j≤V)
    (hw:w≤V) (hdata:data.length≤V) (hs:∀j,(UnaryRecordLookup.wire (support j)).length≤V) (hrad:∀j,rad j≤V):
    Bounded (GridSharedMaster.initial (sharedWords w B RT s rad data support false)
      (fun i=>stageFrame b R N a i w B RT s rad data support 0 false)) V:=by
  exact initial_bound _ _ _ (shared_bound w B RT s rad data support false V hw hrad hdata hs)
    (fun i=>stage_frame_bound b R N a i w B RT s rad data support 0 V (hr i) (hR i) hw hdata hs hrad)
def stageCycleP (d a U w:ℕ) (i:Fin (d+2)):ℕ:=
  Fin.cases (cycleP d a 1 (pairCard 1 d) (1+1*(d+1)) U (frameP d U w) w)
    (Fin.cases (cycleP d a 2 (pairCard 2 d) (1+2*(d+1)) U (frameP d U w) w+d*(8*U+12)+4*U+10)
      (fun _=>cycleP d a (a*2) (pairCard (a*2) d) (2+a*(d+(d+1))) U (frameP d U w) w+
        Fintype.card (allDistinctPair (a*2))*(4*U+5)+4*U+2*w+13)) i
theorem stage_cap_price {d:ℕ} (b:Fin d→ℕ) (R N a U w:ℕ) (i:Fin (d+2))
    (hr:∀j,0<stageRadix b R N a i j) (hR:∀j,stageRadix b R N a i j≤U):
    cap b R N a i * stageCycleP d a U w i+1≤stageP d a U w:=by
  have hb:cap b R N a i≤U^(stageM d a i):=odometer_capacity_bound _ hr U hR
  have hc:U^(stageM d a i)*stageCycleP d a U w i+1=stageClock d a U w i:=by
    induction i using Fin.cases with
    | zero=>rfl
    | succ i=>induction i using Fin.cases with | zero=>rfl | succ i=>rfl
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ hb) _).trans (hc.le.trans (stageClock_le d a U w i))

theorem ordinary_stages {d a:ℕ} (ha:0<a) (U w:ℕ)
    (u v:∀i,Banks d a i→List Bool) (shared:ℕ→Shared d→List Bool) (locals:∀i,Banks d a i→List Bool)
    (p:ℕ→Bool) (flip:Fin (d+2)→Bool) (hflip:∀i,p (i.val+1)=(p i.val ^^ flip i))
    (hshared:Bounded (shared 0) (frameP d U w)) (hlocals:∀i,Bounded (locals i) (frameP d U w))
    (hin:∀i k j,selectors i (p i.val) k=some j→u i k=shared i.val j)
    (hlocal:∀i k,selectors i (p i.val) k=none→u i k=locals i k)
    (hout:∀i k j,selectors i (p i.val) k=some j→v i k=shared (i.val+1) j)
    (htrace:∀i,∃t≤stageP d a U w,∃q r,ends d a i q=some (flip i) ∧
      Ticks (TM2.step (children d a ha i)) t ⟨some (starts d a i),none,u i⟩ ⟨some q,r,v i⟩):
    ∃ tape:TapeCfg Alphabet (Phase d a) Reg, ∃ t≤tapeClock (frameP d U w) (masterClockP d a U w),∃ s,
      GridSharedMaster.Ready (d+2) (shared (d+2)) locals s ∧
      TrCfg (⟨none,none,s⟩:Cfg d a) tape ∧
      Ticks (TM1.step (tr (machine d a ha))) t
        (packedTape (frameP d U w) (GridSharedMaster.cfg (.run (0:Fin (d+2)) (p 0) (starts d a 0)) none (GridSharedMaster.initial (shared 0) locals))) tape:=by
  obtain ⟨n,hn,s,hready,h⟩:=GridSharedMaster.all_stages selectors selectors_inj (starts d a) (ends d a) (children d a ha)
    (child_halt d a ha) u v shared locals p flip hflip (stageP d a U w)
    (fun i j=>selectors_cover i (p i.val) j) hin hlocal hout htrace (by omega)
  have hhalt:TM2.step (machine d a ha) (GridSharedMaster.cfg (.done (p (d+2))) none s)=some (⟨none,none,s⟩:Cfg d a):=rfl
  have ht:=ticks_join h (ticks_one hhalt)
  have hn':n+1≤masterClockP d a U w:=Nat.add_le_add_right hn 1
  obtain ⟨tape,t,ht',hrel,htrace⟩:=ordinary_run ha _ _ (n+1) (frameP d U w) (masterClockP d a U w) ht hn'
    (initial_bound (shared 0) locals _ hshared hlocals)
  exact ⟨tape,t,ht',s,hready,hrel,htrace⟩
end GridSourceMaster
end
end SharpSparseBases.Algorithm.Binary
