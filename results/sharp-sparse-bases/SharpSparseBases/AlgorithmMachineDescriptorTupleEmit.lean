module
public import SharpSparseBases.AlgorithmMachineDescriptorTupleLoad
import Mathlib.Tactic

/-! Actual tuple parser, exact source-job child, and paid rank-bank
retirement in one host. The parser writes directly into the source
context; no index vector is copied or decoded by an oracle. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorTupleEmit
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
abbrev Bank:=DescriptorTupleLoad.Bank
abbrev Alphabet:=DescriptorTupleLoad.Alphabet
abbrev Register:=Option Bool
inductive Phase (K:ℕ)
  | load (p:DescriptorTupleLoad.Phase K) | emit (p:DescriptorEmitJob.Phase)
  | clear (p:FiniteDrain.Phase K) | decIndex | done
  deriving DecidableEq
abbrev Cfg (K:ℕ):=TM2.Cfg Alphabet (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt Alphabet (Phase K) Register
def emitStart:DescriptorEmitJob.Phase:=.setup (.run (LocalRouteCopy.firstPhase DescriptorContext.K))
def indexBank:Bank:=some (.source 19)
def clearSlots {K:ℕ} (rank:Fin K→Fin 20) (i:Fin K):Bank:=some (.source (rank i))
theorem clearSlots_inj {K:ℕ} (rank:Fin K→Fin 20) (hinj:Function.Injective rank):
    Function.Injective (clearSlots rank):=by
  intro a b h
  exact hinj (FiniteFanout.Bank.source.inj (Option.some.inj h))
def identityLayout:Layout Alphabet Alphabet:=⟨Function.Embedding.refl _,fun _=>Equiv.refl Bool⟩
def emitLayout:Layout DescriptorEmitJob.Alphabet Alphabet:=
  ⟨⟨some,Option.some_injective _⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine {K:ℕ} (rank:Fin K→Fin 20) (hinj:Function.Injective rank) (mode:TokenTagStream.Mode) (sgn:Bool):Phase K→Stmt K
  | .load p=>relocate identityLayout Phase.load (fun _=>.emit emitStart) (DescriptorTupleLoad.machine rank hinj p)
  | .emit p=>relocate emitLayout Phase.emit (fun _=>.clear (FiniteDrain.start K)) (DescriptorEmitJob.machine mode sgn p)
  | .clear p=>relocate identityLayout Phase.clear (fun _=>.decIndex) (FiniteDrain.machine (clearSlots rank) p)
  | .decIndex=>.pop indexBank (fun _ _=>none) (.goto fun _=>.done)
  | .done=>.halt
def cfg {K:ℕ} (p:Option (Phase K)) (s:DescriptorEmitJob.Bank→List Bool) (stream:List Bool):Cfg K:=
  ⟨p,none,DescriptorTupleLoad.owners s stream⟩
def emptyRanks {K:ℕ} (rank:Fin K→Fin 20) (s:DescriptorEmitJob.Bank→List Bool):DescriptorEmitJob.Bank→List Bool:=
  fun b=>if ∃ i:Fin K,b=.source (rank i) then [] else s b
theorem emptyRanks_at {K:ℕ} (rank:Fin K→Fin 20) (s:DescriptorEmitJob.Bank→List Bool) (i:Fin K):
    emptyRanks rank s (.source (rank i))=[]:=by simp [emptyRanks]
theorem load_run {K:ℕ} (hK:0<K) (rank:Fin K→Fin 20) (hinj:Function.Injective rank)
    (mode:TokenTagStream.Mode) (sgn:Bool) (x:Fin K→ℕ) (s:DescriptorEmitJob.Bank→List Bool)
    (tail:List Bool) (U:ℕ) (hU:∀ i,x i≤U) (hx:∀ i,s (.source (rank i))=List.replicate (x i) false):
    ∃ n≤K*(U+2)+2,
      Ticks (TM2.step (machine rank hinj mode sgn)) n
        (cfg (some (.load (.read (UnaryTupleRead.start K)))) (emptyRanks rank s) (UnaryTupleRead.wire x++tail))
        (cfg (some (.emit emitStart)) s tail) :=by
  obtain ⟨n,hn,z,h,hl,hv,htail,hx',hf⟩:=DescriptorTupleLoad.encoded hK rank hinj x (emptyRanks rank s) tail U hU (emptyRanks_at rank s)
  have he:z.stk=DescriptorTupleLoad.owners s tail:=by
    funext b
    cases b with
    | none=>exact htail
    | some b=>
      by_cases h:∃ i:Fin K,b=.source (rank i)
      · obtain ⟨i,rfl⟩:=h
        exact (hx' i).trans (hx i).symm
      · have hh:∀ i,b≠.source (rank i):=fun i e=>h ⟨i,e⟩
        rw [hf b hh];simp [DescriptorTupleLoad.owners,emptyRanks,h]
  have hhalt:TM2.step (DescriptorTupleLoad.machine rank hinj) z=some (DescriptorTupleLoad.cfg none s tail):=by
    cases z with
    | mk l v stk=>
      simp only at hl hv he
      subst l;subst v;subst stk;rfl
  have hr:Related identityLayout Phase.load (fun _=>.emit emitStart)
      (DescriptorTupleLoad.cfg (some (.read (UnaryTupleRead.start K))) (emptyRanks rank s) (UnaryTupleRead.wire x++tail))
      (cfg (some (.load (.read (UnaryTupleRead.start K)))) (emptyRanks rank s) (UnaryTupleRead.wire x++tail)):=by
    refine ⟨rfl,rfl,?_⟩
    funext q;change (DescriptorTupleLoad.owners _ _ q).map id=_;simp [DescriptorTupleLoad.cfg]
  obtain ⟨t,ht,hp,_⟩:=halt_to_next identityLayout Phase.load (fun _=>.emit emitStart)
    (DescriptorTupleLoad.machine rank hinj) (machine rank hinj mode sgn) (fun _=>rfl) (ticks_join h (ticks_one hhalt)) hr
  have e:t=DescriptorTupleLoad.owners s tail:=by funext q;have h:=congrFun hp q;change (t q).map id=_ at h;simpa [DescriptorTupleLoad.cfg] using h
  rw [e] at ht
  exact ⟨n+1,by omega,ht⟩

theorem emit_run {K:ℕ} (rank:Fin K→Fin 20) (hinj:Function.Injective rank) (mode:TokenTagStream.Mode) (sgn:Bool)
    (s:DescriptorEmitJob.Bank→List Bool) (tail:List Bool) (z:DescriptorEmitJob.Cfg) (n:ℕ)
    (h:Ticks (TM2.step (DescriptorEmitJob.machine mode sgn)) n ⟨some emitStart,none,s⟩ z)
    (hl:z.l=none) (hv:z.var=none):
    Ticks (TM2.step (machine rank hinj mode sgn)) n (cfg (some (.emit emitStart)) s tail)
      (cfg (some (.clear (FiniteDrain.start K))) z.stk tail):=by
  have hr:Related emitLayout Phase.emit (fun _=>.clear (FiniteDrain.start K))
      (⟨some emitStart,none,s⟩:DescriptorEmitJob.Cfg) (cfg (some (.emit emitStart)) s tail):=by
    refine ⟨rfl,rfl,?_⟩
    funext q;change (s q).map id=s q;simp
  have hz:z=⟨none,none,z.stk⟩:=by cases z;simp_all
  rw [hz] at h
  obtain ⟨t,ht,hp,hf⟩:=halt_to_next emitLayout Phase.emit (fun _=>.clear (FiniteDrain.start K))
    (DescriptorEmitJob.machine mode sgn) (machine rank hinj mode sgn) (fun _=>rfl) h hr
  have e:t=DescriptorTupleLoad.owners z.stk tail:=by
    funext q
    cases q with
    | none=>apply hf;intro b;change none≠some b; simp
    | some b=>have h:=congrFun hp b;change (t (some b)).map id=z.stk b at h;simpa [DescriptorTupleLoad.owners] using h
  rw [e] at ht
  exact ht

theorem clear_run {K:ℕ} (rank:Fin K→Fin 20) (hinj:Function.Injective rank) (mode:TokenTagStream.Mode) (sgn:Bool)
    (s:DescriptorEmitJob.Bank→List Bool) (tail:List Bool) (U:ℕ)
    (hU:∀ q,(DescriptorTupleLoad.owners s tail q).length≤U):
    ∃ n≤K*(U+1)+1,Ticks (TM2.step (machine rank hinj mode sgn)) n
      (cfg (some (.clear (FiniteDrain.start K))) s tail) (cfg (some .decIndex) (emptyRanks rank s) tail):=by
  obtain ⟨n,hn,h⟩:=FiniteDrain.encoded (clearSlots rank) (clearSlots_inj rank hinj)
    (DescriptorTupleLoad.owners s tail) none U hU
  have hr:Related identityLayout Phase.clear (fun _=>.decIndex)
      (FiniteDrain.cfg (some (FiniteDrain.start K)) none (DescriptorTupleLoad.owners s tail))
      (cfg (some (.clear (FiniteDrain.start K))) s tail):=by
    refine ⟨rfl,rfl,?_⟩;funext q;change (DescriptorTupleLoad.owners s tail q).map id=_;simp [FiniteDrain.cfg]
  obtain ⟨t,ht,hp,_⟩:=halt_to_next identityLayout Phase.clear (fun _=>.decIndex)
    (FiniteDrain.machine (clearSlots rank)) (machine rank hinj mode sgn) (fun _=>rfl) h hr
  have he:t=DescriptorTupleLoad.owners (emptyRanks rank s) tail:=by
    funext q
    have hh:=congrFun hp q
    change (t q).map id=FiniteDrain.clearedFrom (clearSlots rank) 0 (DescriptorTupleLoad.owners s tail) q at hh
    rw [List.map_id] at hh
    rw [hh]
    cases q with
    | none=>simp [FiniteDrain.clearedFrom,clearSlots,DescriptorTupleLoad.owners]
    | some b=>simp [FiniteDrain.clearedFrom,clearSlots,emptyRanks,DescriptorTupleLoad.owners]
  rw [he] at ht
  exact ⟨n,hn,ht⟩

theorem dec_run {K:ℕ} (rank:Fin K→Fin 20) (hinj:Function.Injective rank) (mode:TokenTagStream.Mode) (sgn:Bool)
    (s:DescriptorEmitJob.Bank→List Bool) (tail:List Bool) (n:ℕ)
    (h:s (.source 19)=List.replicate (n+1) false):
    Ticks (TM2.step (machine rank hinj mode sgn)) 2 (cfg (some .decIndex) s tail)
      (cfg none (Function.update s (.source 19) (List.replicate n false)) tail):=by
  have hs:TM2.step (machine rank hinj mode sgn) (cfg (some .decIndex) s tail)=
      some (cfg (some .done) (Function.update s (.source 19) (List.replicate n false)) tail):=by
    simp [machine,TM2.step,TM2.stepAux,cfg,indexBank,DescriptorTupleLoad.owners,h,List.replicate_succ]
    funext q
    cases q with
    | none=>rfl
    | some b=>by_cases hb:b=.source 19 <;> simp [Function.update,hb,DescriptorTupleLoad.owners]
  have hhalt:TM2.step (machine rank hinj mode sgn) (cfg (some .done) (Function.update s (.source 19) (List.replicate n false)) tail)=
      some (cfg none (Function.update s (.source 19) (List.replicate n false)) tail):=rfl
  exact ticks_join (ticks_one hs) (ticks_one hhalt)

theorem dec_run_nat {K:ℕ} (rank:Fin K→Fin 20) (hinj:Function.Injective rank) (mode:TokenTagStream.Mode) (sgn:Bool)
    (s:DescriptorEmitJob.Bank→List Bool) (tail:List Bool) (n:ℕ)
    (h:s (.source 19)=List.replicate n false):
    Ticks (TM2.step (machine rank hinj mode sgn)) 2 (cfg (some .decIndex) s tail)
      (cfg none (Function.update s (.source 19) (List.replicate (n-1) false)) tail):=by
  cases n with
  | succ n=>exact dec_run rank hinj mode sgn s tail n h
  | zero=>
    have hs:TM2.step (machine rank hinj mode sgn) (cfg (some .decIndex) s tail)=
        some (cfg (some .done) (Function.update s (.source 19) []) tail):=by
      simp [machine,TM2.step,TM2.stepAux,cfg,indexBank,DescriptorTupleLoad.owners,h]
      funext q
      cases q with
      | none=>rfl
      | some b=>by_cases hb:b=.source 19 <;> simp [Function.update,hb,DescriptorTupleLoad.owners]
    have hhalt:TM2.step (machine rank hinj mode sgn) (cfg (some .done) (Function.update s (.source 19) []) tail)=
      some (cfg none (Function.update s (.source 19) []) tail):=rfl
    exact ticks_join (ticks_one hs) (ticks_one hhalt)

theorem encoded_cycle {K:ℕ} (hK:0<K) (rank:Fin K→Fin 20) (hinj:Function.Injective rank)
    (hidx:∀ i,rank i≠19) (mode:TokenTagStream.Mode) (sgn:Bool)
    (x:Fin K→ℕ) (s:DescriptorEmitJob.Bank→List Bool) (tail:List Bool) (U:ℕ)
    (hU:∀ i,x i≤U) (hx:∀ i,s (.source (rank i))=List.replicate (x i) false)
    (z:DescriptorEmitJob.Cfg) (n idx V:ℕ)
    (h:Ticks (TM2.step (DescriptorEmitJob.machine mode sgn)) n ⟨some emitStart,none,s⟩ z)
    (hl:z.l=none) (hv:z.var=none) (hi:z.stk (.source 19)=List.replicate idx false)
    (hV:∀ q,(DescriptorTupleLoad.owners z.stk tail q).length≤V):
    ∃ t≤K*(U+2)+2+n+K*(V+1)+3,
      Ticks (TM2.step (machine rank hinj mode sgn)) t
        (cfg (some (.load (.read (UnaryTupleRead.start K)))) (emptyRanks rank s) (UnaryTupleRead.wire x++tail))
        (cfg none (Function.update (emptyRanks rank z.stk) (.source 19) (List.replicate (idx-1) false)) tail):=by
  obtain ⟨t,ht,hload⟩:=load_run hK rank hinj mode sgn x s tail U hU hx
  have hemit:=emit_run rank hinj mode sgn s tail z n h hl hv
  obtain ⟨u,hu,hclear⟩:=clear_run rank hinj mode sgn z.stk tail V hV
  have hn:emptyRanks rank z.stk (.source 19)=List.replicate idx false:=by
    have hn:¬∃ i:Fin K,(FiniteFanout.Bank.source 19:DescriptorEmitJob.Bank)=.source (rank i):=by
      rintro ⟨i,e⟩
      exact hidx i (FiniteFanout.Bank.source.inj e).symm
    rw [emptyRanks,ite_eq_right hn,hi]
  have hdec:=dec_run_nat rank hinj mode sgn (emptyRanks rank z.stk) tail idx hn
  exact ⟨t+n+u+2,by omega,ticks_join (ticks_join (ticks_join hload hemit) hclear) hdec⟩

end SharpSparseBases.Algorithm.Binary.DescriptorTupleEmit
