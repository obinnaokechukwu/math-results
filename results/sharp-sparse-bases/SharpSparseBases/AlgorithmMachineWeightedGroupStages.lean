module
public import SharpSparseBases.AlgorithmMachineWeightedGroupLayout
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedGroup
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
noncomputable section
variable {d a:ℕ}
def threshRaw (C r g:ℕ) (out:List Bool):WeightedThresholdMaster.Bank→List Bool:=
  (WeightedThresholdMaster.input 0 C 0 r g [] [] [] [] out).stk
def midState (s:Bank d a→List Bool) (mid:List Bool):Bank d a→List Bool:=
  Function.update s (.middle .out) mid

theorem grid_run (ha:0<a) (s z:GridChosenProvision.Bank d a→List Bool) (C r g:ℕ)
    (out:List Bool) (n:ℕ)
    (h:Ticks (TM2.step (GridChosenProvision.machine d a ha)) n
      ⟨some (.choose (GridPrep.startPhase d a)),none,s⟩ ⟨none,none,z⟩):
    Ticks (TM2.step (machine d a ha)) n (input s C r g out)
      ⟨some (.middle (GridMiddleMaskLoop.phaseAt d d)),none,owners z (threshRaw C r g out)⟩:=by
  apply exact_handoff (gridLayout d a) Phase.grid (fun _=>.middle (GridMiddleMaskLoop.phaseAt d d))
    (GridChosenProvision.machine d a ha) (machine d a ha) (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;change (s j).map id=s j;simp
  · funext j;change (z j).map id=z j;simp
  · intro j hj
    cases j with
    | grid j=>exact (hj j rfl).elim
    | _=>rfl

theorem middle_ready (s:GridChosenProvision.Bank d a→List Bool) (ts:WeightedThresholdMaster.Bank→List Bool)
    (rs ss:Fin d→List Bool) (hr:∀ i,s (.inl (GridChosenProvision.rank i))=rs i)
    (hs:∀ i,s (.inl (GridChosenProvision.radial (GridChosenProvision.middleIndex i)))=ss i):
    project (middleLayout d a) (owners s ts)=GridMiddleMaskLoop.owners rs ss []:=by
  funext j
  change (owners s ts (middleSlot j)).map id=_
  rw [List.map_id]
  cases j with
  | rank i=>exact hr i
  | size i=>exact hs i
  | _=>rfl

theorem middle_output (s:GridChosenProvision.Bank d a→List Bool) (ts:WeightedThresholdMaster.Bank→List Bool)
    (rs ss:Fin d→List Bool) (hr:∀ i,s (.inl (GridChosenProvision.rank i))=rs i)
    (hs:∀ i,s (.inl (GridChosenProvision.radial (GridChosenProvision.middleIndex i)))=ss i) (mid:List Bool):
    project (middleLayout d a) (midState (owners s ts) mid)=GridMiddleMaskLoop.owners rs ss mid:=by
  funext j
  change (midState (owners s ts) mid (middleSlot j)).map id=_
  rw [List.map_id]
  cases j with
  | rank i=>simpa [midState,middleSlot,rankOwner,owners,GridMiddleMaskLoop.owners,Function.update] using hr i
  | size i=>simpa [midState,middleSlot,sizeOwner,owners,GridMiddleMaskLoop.owners,Function.update] using hs i
  | out=>simp [midState,middleSlot,GridMiddleMaskLoop.owners]
  | _=>rfl

theorem middle_run (ha:0<a) (s:GridChosenProvision.Bank d a→List Bool) (ts:WeightedThresholdMaster.Bank→List Bool)
    (rs ss:Fin d→List Bool) (hr:∀ i,s (.inl (GridChosenProvision.rank i))=rs i)
    (hs:∀ i,s (.inl (GridChosenProvision.radial (GridChosenProvision.middleIndex i)))=ss i)
    (mid:List Bool) (n:ℕ)
    (h:Ticks (TM2.step GridMiddleMaskLoop.machine) n
      (GridMiddleMaskLoop.cfg (some (GridMiddleMaskLoop.phaseAt d d)) none rs ss [])
      (GridMiddleMaskLoop.cfg none none rs ss mid)):
    Ticks (TM2.step (machine d a ha)) n
      ⟨some (.middle (GridMiddleMaskLoop.phaseAt d d)),none,owners s ts⟩
      ⟨some (.guard (.scan false)),none,midState (owners s ts) mid⟩:=by
  apply exact_handoff (middleLayout d a) Phase.middle (fun _=>.guard (.scan false))
    GridMiddleMaskLoop.machine (machine d a ha) (fun _=>rfl) h
  · exact ⟨rfl,rfl,middle_ready s ts rs ss hr hs⟩
  · exact middle_output s ts rs ss hr hs mid
  · intro j hj
    have hne:j≠Bank.middle .out:=fun h=>hj .out h
    exact Function.update_of_ne hne _ _

theorem guard_run (ha:0<a) (u:Bank d a→List Bool) (I:List Bool)
    (hi:u tableI=I) (hs:u .guardSaved=[]):
    Ticks (TM2.step (machine d a ha)) (2*I.length+3)
      ⟨some (.guard (.scan false)),none,u⟩
      ⟨some .decideGuard,some (I.any id),u⟩:=by
  have hv:project (guardLayout d a) u=WordNonzero.owners I []:=by
    funext j
    change (u (guardSlot j)).map id=_
    rw [List.map_id]
    cases j with | word=>exact hi | saved=>exact hs
  apply exact_handoff (guardLayout d a) Phase.guard (fun _=>.decideGuard)
    WordNonzero.machine (machine d a ha) (fun _=>rfl) (WordNonzero.encoded I none)
  · exact ⟨rfl,rfl,hv⟩
  · exact hv
  · intro j _;rfl

theorem guard_false (ha:0<a) (u:Bank d a→List Bool):
    Ticks (TM2.step (machine d a ha)) 2 ⟨some .decideGuard,some false,u⟩ ⟨none,none,u⟩:=by
  exact ticks_join (ticks_one (by rfl)) (ticks_one (by rfl))

theorem guard_true (ha:0<a) (u:Bank d a→List Bool):
    Ticks (TM2.step (machine d a ha)) 2 ⟨some .decideGuard,some true,u⟩
      ⟨some (.threshold (.triples .lNext)),none,u⟩:=by
  exact ticks_join (ticks_one (by rfl)) (ticks_one (by rfl))

theorem threshold_run (ha:0<a) (u:Bank d a→List Bool) (v z:WeightedThresholdMaster.Bank→List Bool) (n:ℕ)
    (hv:project (thresholdLayout d a) u=v)
    (h:Ticks (TM2.step WeightedThresholdMaster.machine) n ⟨some (.triples .lNext),none,v⟩
      ⟨none,none,z⟩):
    ∃ result,Ticks (TM2.step (machine d a ha)) (n+1)
      ⟨some (.threshold (.triples .lNext)),none,u⟩ ⟨none,none,result⟩ ∧
      result (.threshold .out)=z .out:=by
  have hr:Related (thresholdLayout d a) Phase.threshold (fun _=>.done)
      (⟨some (.triples .lNext),none,v⟩:WeightedThresholdMaster.Cfg)
      (⟨some (.threshold (.triples .lNext)),none,u⟩:Cfg d a):=⟨rfl,rfl,hv⟩
  obtain ⟨w,h',hp,_⟩:=halt_to_next (thresholdLayout d a) Phase.threshold (fun _=>.done)
    WeightedThresholdMaster.machine (machine d a ha) (fun _=>rfl) h hr
  have he:w (.threshold .out)=z .out:=by
    have ep:=congrFun hp WeightedThresholdMaster.Bank.out
    change (w (.threshold .out)).map id=z .out at ep
    simpa using ep
  have hh:TM2.step (machine d a ha) ⟨some .done,none,w⟩=some ⟨none,none,w⟩:=rfl
  exact ⟨w,ticks_join h' (ticks_one hh),he⟩

end
end SharpSparseBases.Algorithm.Binary.WeightedGroup
