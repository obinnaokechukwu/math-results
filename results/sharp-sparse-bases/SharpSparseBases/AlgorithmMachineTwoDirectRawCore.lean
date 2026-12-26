module
public import SharpSparseBases.AlgorithmMachineTwoDirectRawProjection
public import SharpSparseBases.AlgorithmMachineTwoDirectRawDataAlias
public import SharpSparseBases.AlgorithmMachineTwoDirectScratchSeed

/-! One literal machine from raw source setup through physical seed
preparation and actual prepared outer controller. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectRawProgram
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoSampleRowSource TwoDirectFeedback
open TwoDirectPreparedOuter (H D)
open TwoDirectRawLayout
open TwoDirectRawDataAlias (dataRoute dataRoute_inj route_disjoint rawWords hostWords terminal_fuel raw_dimensions)
noncomputable section
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
set_option maxHeartbeats 5000000
local instance hEq:DecidableEq H:=TwoDirectRoundHost.bankEq
local instance hFinite:Fintype H:=TwoDirectOuter.hFinite
abbrev Bank:=TwoDirectRawLayout.Bank
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | raw (p:TwoOriginalPivotWidth.Phase) | seed (p:TwoDirectScratchSeed.Phase)
  | queue | outer (p:TwoDirectPreparedOuter.Phase) | done
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
theorem dr_inj:∀ i j k,dataRoute i=some k→dataRoute j=some k→i=j:=
  fun _ _ _ hi hj=>dataRoute_inj hi hj
theorem dr_disjoint:∀ j k,dataRoute j=some k→¬reserved k:=by
  intro j k h hk
  have hh:=route_disjoint h
  rcases hk with rfl|rfl|rfl|rfl|rfl
  · exact hh.1 rfl
  · exact hh.2.1 rfl
  · exact hh.2.2.1 rfl
  · exact hh.2.2.2.1 rfl
  · exact hh.2.2.2.2 rfl
def qOwner:Bank:=hostSlot dataRoute (.inl TwoDirectRoundHost.queueKey)
def machine:Phase→Stmt
  | .raw p=>relocate rawLayout .raw (fun _=>.seed .seed) (TwoOriginalPivotWidth.machine p)
  | .seed p=>relocate (seedLayout dataRoute dr_inj dr_disjoint) .seed (fun _=>.queue) (TwoDirectScratchSeed.machine p)
  | .queue=>.push qOwner (fun _=>false) (.goto fun _=>.outer (.copy (.run (LocalRouteCopy.firstPhase D))))
  | .outer p=>relocate (outerLayout dataRoute dr_inj dr_disjoint) .outer (fun _=>.done) (TwoDirectPreparedOuter.machine p)
  | .done=>.halt
def input (tab:List Bool) (N C x:ℕ):Cfg:=
  ⟨(TwoOriginalPivotWidth.input tab N C x).l.map Phase.raw,none,rawOwners (TwoOriginalPivotWidth.input tab N C x).stk⟩
def afterRaw (s:R→List Bool):Cfg:=⟨some (.seed .seed),none,rawOwners s⟩
def bestKey:Bank:=outerSlot dataRoute TwoDirectOuter.bestKey
theorem raw_stage (tab:List Bool) (N C x:ℕ) (M req M' I:List Bool) (n:ℕ)
    (h:Ticks (TM2.step TwoOriginalPivotWidth.machine) n (TwoOriginalPivotWidth.input tab N C x) (TwoOriginalPivotWidth.output tab N C x M req M' I)):
    Ticks (TM2.step machine) n (input tab N C x) (afterRaw (TwoOriginalPivotWidth.output tab N C x M req M' I).stk):=by
  have hr:Related rawLayout Phase.raw (fun _=>.seed .seed) (TwoOriginalPivotWidth.input tab N C x) (input tab N C x):=by
    refine ⟨rfl,rfl,?_⟩;funext j;exact List.map_id _
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next rawLayout Phase.raw (fun _=>.seed .seed)
    TwoOriginalPivotWidth.machine machine (fun _=>rfl) h hr
  have e:u=rawOwners (TwoOriginalPivotWidth.output tab N C x M req M' I).stk:=by
    funext j;cases j with
    | raw k=>have hh:=congrFun hp k
             change (u (.raw k)).map id=(TwoOriginalPivotWidth.output tab N C x M req M' I).stk k at hh
             simpa [rawOwners] using hh
    | _=>exact hf _ (by intro k e;cases e)
  subst u;exact hu
theorem seed_stage (s:R→List Bool) (he:∀ i,preHost dataRoute s (TwoDirectScratchSeed.slots i)=[]):
    ∃ u,
      Ticks (TM2.step machine)
        (1+LocalRouteCopy.priceFrom TwoDirectScratchSeed.route 0 (TwoDirectScratchSeed.ready (s xKey) (s wKey))+2)
        (afterRaw s) ⟨some .queue,none,u⟩ ∧
      (∀ j,u (hostSlot dataRoute j)=TwoDirectScratchSeed.filled (preHost dataRoute s) (s xKey) (s wKey) j) ∧
      (∀ k,(∀ j,k≠seedSlot dataRoute j)→u k=rawOwners s k):=by
  have h:=TwoDirectScratchSeed.encoded_seeds (preHost dataRoute s) (s xKey) (s wKey) he
  have hr:Related (seedLayout dataRoute dr_inj dr_disjoint) Phase.seed (fun _=>.queue)
    (TwoDirectScratchSeed.cfg (some .seed) (preHost dataRoute s) (TwoDirectScratchSeed.initial (s xKey) (s wKey)))
    (afterRaw s):=by
    refine ⟨rfl,rfl,?_⟩
    funext j
    change (rawOwners s (seedSlot dataRoute j)).map id=FiniteFanout.owners (preHost dataRoute s) (preSeed s) j
    rw [List.map_id];exact init_seed dataRoute s j
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (seedLayout dataRoute dr_inj dr_disjoint) Phase.seed (fun _=>.queue)
    TwoDirectScratchSeed.machine machine (fun _=>rfl) h hr
  refine ⟨u,hu,?_,hf⟩
  intro j
  have hh:=congrFun hp (.child j)
  change (u (hostSlot dataRoute j)).map id=TwoDirectScratchSeed.filled (preHost dataRoute s) (s xKey) (s wKey) j at hh
  simpa using hh
theorem queue_step (u:Bank→List Bool):
    Ticks (TM2.step machine) 1 ⟨some .queue,none,u⟩
      ⟨some (.outer (.copy (.run (LocalRouteCopy.firstPhase D)))),none,Function.update u qOwner (false::u qOwner)⟩:=ticks_one rfl
theorem outer_run (u:Bank→List Bool) (host:H→List Bool) (fuel row col:List Bool)
    (hu:project (outerLayout dataRoute dr_inj dr_disjoint) u=(TwoDirectPreparedOuter.input host fuel row col).stk)
    (z:TwoDirectPreparedOuter.Cfg) (n:ℕ)
    (h:Ticks (TM2.step TwoDirectPreparedOuter.machine) n (TwoDirectPreparedOuter.input host fuel row col) z)
    (hl:z.l=none) (hv:z.var=none):
    ∃ out:Cfg,Ticks (TM2.step machine) (n+1)
      ⟨some (.outer (.copy (.run (LocalRouteCopy.firstPhase D)))),none,u⟩ out ∧
      out.l=none ∧ out.var=none ∧ out.stk bestKey=z.stk TwoDirectOuter.bestKey:=by
  have e:z=⟨none,none,z.stk⟩:=by cases z;congr
  have hz:=h;rw [e] at hz
  have hr:Related (outerLayout dataRoute dr_inj dr_disjoint) Phase.outer (fun _=>.done)
    (TwoDirectPreparedOuter.input host fuel row col)
    ⟨some (.outer (.copy (.run (LocalRouteCopy.firstPhase D)))),none,u⟩:=⟨rfl,rfl,hu⟩
  obtain ⟨v,hv',hp,_⟩:=halt_to_next (outerLayout dataRoute dr_inj dr_disjoint) Phase.outer (fun _=>.done)
    TwoDirectPreparedOuter.machine machine (fun _=>rfl) hz hr
  have hh:=congrFun hp TwoDirectOuter.bestKey
  change (v bestKey).map id=z.stk TwoDirectOuter.bestKey at hh
  exact ⟨⟨none,none,v⟩,ticks_join hv' (ticks_one rfl),rfl,rfl,by simpa using hh⟩
end
end SharpSparseBases.Algorithm.Binary.TwoDirectRawProgram
