module
public import SharpSparseBases.AlgorithmMachineTwoDirectRawCore
public import SharpSparseBases.AlgorithmMachineTwoDirectRawClockBounds

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectRawProgram
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoSampleRowSource TwoDirectFeedback
open TwoDirectPreparedOuter (H D)
open TwoDirectRawLayout
open TwoDirectRoundRefresh (keep template)
open TwoDirectRawDataAlias (dataRoute route_none rawWords hostWords terminal_fuel raw_dimensions)
noncomputable section
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
set_option maxHeartbeats 5000000
local instance hEq2:DecidableEq H:=TwoDirectRoundHost.bankEq
local instance hFinite2:Fintype H:=TwoDirectOuter.hFinite
abbrev queueHost:H:=.inl TwoDirectRoundHost.queueKey
theorem queue_none:dataRoute queueHost=none:=route_none TwoDirectRoundRefresh.keep_queue
theorem qOwner_eq:qOwner=.host queueHost:=by simp [qOwner,hostSlot,queue_none]
theorem slots_empty (s:R→List Bool) (i:Fin 11):preHost dataRoute s (TwoDirectScratchSeed.slots i)=[]:=by
  simp [preHost,route_none (TwoDirectScratchSeed.seed_keep i)]
variable {N C:ℕ}
def fillCorrect (T:TwoTable N C N) (x:Fin N):Prop:=
  ∀ j,TwoDirectScratchSeed.filled (preHost dataRoute (rawWords T x))
    (rawWords T x xKey) (rawWords T x wKey) j=if j=queueHost then [] else hostWords T x j
theorem queue_projection (T:TwoTable N C N) (x:Fin N) (u:Bank→List Bool)
    (hu:∀ j,u (hostSlot dataRoute j)=TwoDirectScratchSeed.filled (preHost dataRoute (rawWords T x))
        (rawWords T x xKey) (rawWords T x wKey) j)
    (hf:∀ k,(∀ j,k≠seedSlot dataRoute j)→u k=rawOwners (rawWords T x) k)
    (hfill:fillCorrect T x):
    project (outerLayout dataRoute dr_inj dr_disjoint) (Function.update u qOwner (false::u qOwner))=
      (TwoDirectPreparedOuter.input (hostWords T x) (List.replicate C false) (TwoDirectOuter.terminalSeedRow x) (TwoDirectOuter.terminalSeedCol N)).stk:=by
  have hq:u qOwner=[]:=by rw [show qOwner=hostSlot dataRoute queueHost from rfl,hu,hfill];simp
  have hterm:=terminal_fuel T x
  funext j
  change ((Function.update u qOwner (false::u qOwner)) (outerSlot dataRoute j)).map id=_
  rw [List.map_id]
  cases j with
  | frame j=>cases j with
    | child j=>
      change Function.update u qOwner (false::u qOwner) (hostSlot dataRoute j)=hostWords T x j
      by_cases hj:j=queueHost
      · subst j
        change Function.update u qOwner (false::u qOwner) qOwner=_
        rw [Function.update_self,hq]
        rfl
      · have hne:hostSlot dataRoute j≠qOwner:=fun h=>hj (host_inj dataRoute dr_inj h)
        rw [Function.update_of_ne hne,hu,hfill]
        simp [hj]
    | source j=>
      change Function.update u qOwner (false::u qOwner) (.template j)=[]
      have hne:(TwoDirectRawLayout.Bank.template j)≠qOwner:=by rw [qOwner_eq];intro e;cases e
      rw [Function.update_of_ne hne,hf _ (seed_template_frame dataRoute j)]
      rfl
    | work=>
      change Function.update u qOwner (false::u qOwner) .templateWork=[]
      have hne:TwoDirectRawLayout.Bank.templateWork≠qOwner:=by rw [qOwner_eq];intro e;cases e
      rw [Function.update_of_ne hne,hf _ (seed_work_frame dataRoute)]
      rfl
  | fuel=>
    change Function.update u qOwner (false::u qOwner) (.raw fuelKey)=List.replicate C false
    have hne:(TwoDirectRawLayout.Bank.raw fuelKey)≠qOwner:=by rw [qOwner_eq];intro e;cases e
    rw [Function.update_of_ne hne,hf _ (seed_raw_frame dataRoute dr_disjoint fuelKey (Or.inl rfl))]
    exact hterm.1
  | terminalRow=>
    change Function.update u qOwner (false::u qOwner) (.raw rowKey)=TwoDirectOuter.terminalSeedRow x
    have hne:(TwoDirectRawLayout.Bank.raw rowKey)≠qOwner:=by rw [qOwner_eq];intro e;cases e
    rw [Function.update_of_ne hne,hf _ (seed_raw_frame dataRoute dr_disjoint rowKey (Or.inr (Or.inl rfl)))]
    exact hterm.2.1
  | terminalCol=>
    change Function.update u qOwner (false::u qOwner) (.raw colKey)=TwoDirectOuter.terminalSeedCol N
    have hne:(TwoDirectRawLayout.Bank.raw colKey)≠qOwner:=by rw [qOwner_eq];intro e;cases e
    rw [Function.update_of_ne hne,hf _ (seed_raw_frame dataRoute dr_disjoint colKey (Or.inr (Or.inr rfl)))]
    exact hterm.2.2
  | checkSaved=>
    change Function.update u qOwner (false::u qOwner) .checkSaved=[]
    have hne:TwoDirectRawLayout.Bank.checkSaved≠qOwner:=by rw [qOwner_eq];intro e;cases e
    rw [Function.update_of_ne hne,hf _ (seed_check_frame dataRoute)]
    rfl
theorem template_bound (T:TwoTable N C N) (x:Fin N) (X w:ℕ) (hN:N≤X) (hC:C≤X):
    TwoDirectOuter.templateFits keep (template T x w) (TwoDirectRoundHost.inputMax X w):=
  fun j _=>TwoDirectRoundHost.input_bound false X w T ∅ x emptyGridBox emptyGridBox false hN hC j
theorem actual_conditional (T:TwoTable N C N) (x:Fin N)
    (hfill:fillCorrect T x)
    (hCorrect:TwoDirectOuter.rearmCorrect keep (template T x (TwoPivotWidthSource.width N C)) T x (TwoPivotWidthSource.width N C))
    (hEq:StaticFrameRefresh.source keep (hostWords T x)=StaticFrameRefresh.source keep (template T x (TwoPivotWidthSource.width N C))):
    let X:=N+C
    let tab:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
    ∃ n≤TwoDirectRawClockBounds.clockP X,∃ z:Cfg,
      Ticks (TM2.step machine) n (input tab N C x.val) z ∧
      z.l=none ∧ z.var=none ∧ z.stk bestKey=Recount.sourceRow (order N) (directTwoProgram T x Finset.univ):=by
  intro X tab
  let w:=TwoPivotWidthSource.width N C
  let V:=TwoDirectRoundHost.inputMax X w
  have hw:w=TwoDirectRawClockBounds.width X:=TwoPivotWidthSource.width_eq N C
  have hN:N≤X:=by dsimp [X];omega
  have hC:C≤X:=by dsimp [X];omega
  have hL:=DirectRequestLoop.table_bound T X hN hC hN
  obtain ⟨n,hn,h1⟩:=TwoOriginalPivotWidth.encoded_source T x
  have h1':Ticks (TM2.step machine) n (input tab N C x.val) (afterRaw (rawWords T x)):=raw_stage _ _ _ _ _ _ _ _ _ h1
  have hn':n≤TwoOriginalPivotWidth.clockP X:=hn.trans (TwoOriginalPivotWidth.price_bound hN hC (x.isLt.le.trans hN) hL)
  obtain ⟨u,h2,hu,hf⟩:=seed_stage (rawWords T x) (slots_empty _)
  have h3:=queue_step u
  have hp:=queue_projection T x u hu hf hfill
  have hwpos:0<w:=by rw [hw];unfold TwoDirectRawClockBounds.width;omega
  have hV:=template_bound T x X w hN hC
  obtain ⟨m,hm,z,h4,hl,hvar,hbest⟩:=TwoDirectPreparedOuter.actual T x X 0 w V (Nat.le_refl _) hwpos
    (TwoPivotWidthSource.fits N C) hN hC hV hCorrect hEq
  obtain ⟨out,h5,hol,hov,hob⟩:=outer_run _ (hostWords T x) (List.replicate C false)
    (TwoDirectOuter.terminalSeedRow x) (TwoDirectOuter.terminalSeedCol N) hp z m h4 hl hvar
  have hxw:=raw_dimensions T x
  have hseed:1+LocalRouteCopy.priceFrom TwoDirectScratchSeed.route 0
    (TwoDirectScratchSeed.ready (rawWords T x xKey) (rawWords T x wKey))+2
      ≤11*(2*(X+w+3)+4)+4:=by
    have hx:(rawWords T x xKey).length≤X:=by rw [show rawWords T x xKey=List.replicate x.val false from hxw.2.2.1,List.length_replicate];exact x.isLt.le.trans hN
    have hw':(rawWords T x wKey).length≤w:=by rw [show rawWords T x wKey=List.replicate w false from hxw.2.2.2.2,List.length_replicate]
    exact TwoDirectScratchSeed.price_bound _ _ (X+w+3) (by omega) (by omega) (by omega)
  refine ⟨n+(_+1)+(m+1),?_,out,ticks_join (ticks_join h1' (ticks_join h2 h3)) h5,hol,hov,hob.trans hbest⟩
  change m≤TwoDirectPreparedOuter.clockMax X w (TwoDirectRoundHost.inputMax X w) at hm
  unfold TwoDirectRawClockBounds.clockP TwoDirectRawClockBounds.V TwoDirectRawClockBounds.seedClock
  rw [←hw]
  omega
end
end SharpSparseBases.Algorithm.Binary.TwoDirectRawProgram
