module
public import SharpSparseBases.AlgorithmMachineTwoDirectOuterCore

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectOuter
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoSampleRowSource TwoDirectFeedback
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
local instance hEq2:DecidableEq H:=TwoDirectOuter.hEq
local instance hFinite2:Fintype H:=TwoDirectOuter.hFinite
theorem round_stage (keep:H→Bool) (side:Bool) (a b:TwoDirectRoundHost.Cfg) (n:ℕ)
    (ha:a.l=some (.gen side (.residual (.copy .rows .take)))) (hav:a.var=none) (hb:b.l=none) (hbv:b.var=none)
    (h:Ticks (TM2.step TwoDirectRoundHost.machine) n a b)
    (src:Fin (StaticFrameRefresh.D keep)→List Bool) (fuel row col:List Bool):
    Ticks (TM2.step (machine keep)) n
      (cfg (some (.round side (.gen side (.residual (.copy .rows .take))))) none a.stk src fuel row col)
      (cfg (some (.refresh (!side) (.drain (FiniteDrain.start (StaticFrameRefresh.D keep))))) none b.stk src fuel row col):=by
  have hr:Related (hostLayout _) (Phase.round side)
      (fun _=>.refresh (!side) (.drain (FiniteDrain.start (StaticFrameRefresh.D keep)))) a
      (cfg (some (.round side (.gen side (.residual (.copy .rows .take))))) none a.stk src fuel row col):=by
    refine ⟨?_,hav.symm,?_⟩
    · simp [ha,cfg,Label]
    · funext j;change (a.stk j).map id=a.stk j;simp
  have e:b=⟨none,none,b.stk⟩:=by cases b;congr
  rw [e] at h
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (hostLayout _) (Phase.round side)
    (fun _=>.refresh (!side) (.drain (FiniteDrain.start (StaticFrameRefresh.D keep))))
    TwoDirectRoundHost.machine (machine keep) (fun _=>rfl) h hr
  have he:u=owners b.stk src fuel row col:=by
    funext j;cases j with
    | frame j=>cases j with
      | child k=>have h:=congrFun hp k
                 change (u (.frame (.child k))).map id=b.stk k at h
                 simpa [owners,FiniteFanout.owners] using h
      | source k=>exact hf _ (by intro q e;cases e)
      | work=>exact hf _ (by intro q e;cases e)
    | _=>exact hf _ (by intro q e;cases e)
  subst u;exact hu
theorem refresh_stage (keep:H→Bool) (side:Bool) (host template:H→List Bool) (U V:ℕ)
    (hD:0<StaticFrameRefresh.D keep) (hU:∀k,keep k=false→(host k).length≤U)
    (hV:∀k,keep k=false→(template k).length≤V) (fuel row col:List Bool):
    ∃ n≤Fintype.card H*(U+1)+1+(Fintype.card H*(2*V+4)+3),Ticks (TM2.step (machine keep)) n
      (cfg (some (.refresh side (.drain (FiniteDrain.start (StaticFrameRefresh.D keep))))) none host
        (StaticFrameRefresh.source keep template) fuel row col)
      (cfg (some (.head side)) none (StaticFrameRefresh.refreshed keep host template) (StaticFrameRefresh.source keep template) fuel row col):=by
  obtain ⟨n,hn,h⟩:=StaticFrameRefresh.encoded keep host template U V hD hU hV
  let src:=StaticFrameRefresh.source keep template
  have hr:Related (refreshLayout keep) (Phase.refresh side) (fun _=>.head side)
    (StaticFrameRefresh.cfg keep (some (.drain (FiniteDrain.start (StaticFrameRefresh.D keep)))) host src)
    (cfg (some (.refresh side (.drain (FiniteDrain.start (StaticFrameRefresh.D keep))))) none host src fuel row col):=by
    refine ⟨rfl,rfl,?_⟩;funext j
    change (FiniteFanout.owners host src j).map id=_
    rw [List.map_id];rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (refreshLayout keep) (Phase.refresh side) (fun _=>.head side)
    (StaticFrameRefresh.machine keep) (machine keep) (fun _=>rfl) h hr
  have he:u=owners (StaticFrameRefresh.refreshed keep host template) src fuel row col:=by
    funext j;cases j with
    | frame j=>have h:=congrFun hp j
               change (u (.frame j)).map id=FiniteFanout.owners (StaticFrameRefresh.refreshed keep host template) src j at h
               simpa [owners] using h
    | _=>exact hf _ (by intro q e;cases e)
  subst u;exact ⟨n,hn,hu⟩
variable {N r:ℕ}
def terminalSeedRow (x:Fin N):List Bool:=Bitmap.mask ({x}:Finset (Fin N))
def terminalSeedCol (N:ℕ):List Bool:=Bitmap.mask (∅:Finset (Fin N))
def bestKey {D:ℕ}:Bank D:=.frame (.child (.inr (.inr TwoCompletionLedger.best)))
def terminalChoice (useFinish:Bool) (T:TwoTable N r N) (x:Fin N) (cur:TwoBox N N):TwoBox N N:=
  if useFinish then unionGridBox cur (directFinish T x ∅) else cur
def terminalBest (useFinish valid:Bool) (T:TwoTable N r N) (x:Fin N) (cur old:TwoBox N N):TwoBox N N:=
  if valid then TwoCompletionCompare.minBox old (terminalChoice useFinish T x cur) else terminalChoice useFinish T x cur
theorem empty_row (T:TwoTable N r N) (x:Fin N):Bitmap.mask (directFinish T x ∅).rows=terminalSeedRow x:=rfl
theorem empty_col (T:TwoTable N r N) (x:Fin N):Bitmap.mask (directFinish T x ∅).last=terminalSeedCol N:=by
  simp [directFinish,twoBox,terminalSeedCol]
theorem terminal_projection (keep:H→Bool) (side useFinish:Bool) (T:TwoTable N r N) (x:Fin N) (w:ℕ) (cur old:TwoBox N N) (valid:Bool)
    (src:Fin (StaticFrameRefresh.D keep)→List Bool) (fuel:List Bool):
    let host:=(TwoDirectRoundHost.input side T ∅ x w cur old valid).stk
    project (terminalLayout _ side) (owners host src fuel (terminalSeedRow x) (terminalSeedCol N))=
      (TwoCompletionLedger.input useFinish valid (Recount.sourceRow (order N) cur) (terminalSeedRow x) (terminalSeedCol N)
        (Recount.sourceRow (order N) old)).stk:=by
  intro host
  funext j
  change (owners host src fuel (terminalSeedRow x) (terminalSeedCol N) (terminalSlot _ side j)).map id=_
  rw [List.map_id]
  cases j with
  | now j=>cases j with
    | current=>
      change TwoDirectRoundHost.feedbackWords side T ∅ cur [false] (TwoDirectRoundHost.currentKey side)=_
      rw [TwoDirectRoundHost.current_exact];rfl
    | row=>rfl
    | col=>rfl
    | union j=>cases j <;> rfl
    | work=>rfl
  | cmp j=>cases j with
    | mask b=>cases b <;> rfl
    | count b=>cases b <;> rfl
    | _=>rfl
  | rev=>rfl
theorem terminal_mask (useFinish valid:Bool) (T:TwoTable N r N) (x:Fin N) (cur old:TwoBox N N):
    (TwoCompletionLedger.output useFinish valid (Recount.sourceRow (order N) cur) (terminalSeedRow x) (terminalSeedCol N)
      (Recount.sourceRow (order N) old)).stk TwoCompletionLedger.best=Recount.sourceRow (order N) (terminalBest useFinish valid T x cur old):=by
  change TwoCompletionCompare.choose valid (Recount.sourceRow (order N) old)
    (TwoCompletionLedger.candidate useFinish (Recount.sourceRow (order N) cur) (terminalSeedRow x) (terminalSeedCol N))=_
  unfold TwoCompletionLedger.candidate
  rw [←empty_row T x,←empty_col T x,←source_payload,Round.rowUnion]
  cases useFinish
  · exact TwoCompletionCompare.choose_mask valid old cur
  · exact TwoCompletionCompare.choose_mask valid old (unionGridBox cur (directFinish T x ∅))
theorem terminal_stage (keep:H→Bool) (side useFinish:Bool) (T:TwoTable N r N) (x:Fin N) (w:ℕ) (cur old:TwoBox N N) (valid:Bool)
    (src:Fin (StaticFrameRefresh.D keep)→List Bool) (fuel:List Bool):
    ∃ n≤TwoCompletionLedger.price (2*N) N N (2*N)+1,∃ z,
      Ticks (TM2.step (machine keep)) n
       (cfg (some (.terminal side (.now (.copy (if useFinish then 0 else 3) .take)))) none
         (TwoDirectRoundHost.input side T ∅ x w cur old valid).stk src fuel (terminalSeedRow x) (terminalSeedCol N))
       z ∧ z.l=none ∧ z.var=none ∧ z.stk bestKey=Recount.sourceRow (order N) (terminalBest useFinish valid T x cur old):=by
  let c:=Recount.sourceRow (order N) cur
  let b:=Recount.sourceRow (order N) old
  let row:=terminalSeedRow x
  let col:=terminalSeedCol N
  have hc:c.length=2*N:=by simp [c,Recount.sourceRow,order_length]
  have hb:b.length=2*N:=by simp [b,Recount.sourceRow,order_length]
  have hr:row.length=N:=Bitmap.mask_length _
  have hl:col.length=N:=Bitmap.mask_length _
  obtain ⟨n,hn,h⟩:=TwoCompletionLedger.encoded useFinish valid c row col b (by rw [hc,List.length_append,hr,hl];omega)
  rw [hc,hr,hl,hb] at hn
  have hp:Related (terminalLayout _ side) (Phase.terminal side) (fun _=>.done)
      (TwoCompletionLedger.input useFinish valid c row col b)
      (cfg (some (.terminal side (.now (.copy (if useFinish then 0 else 3) .take)))) none
        (TwoDirectRoundHost.input side T ∅ x w cur old valid).stk src fuel row col):=
    ⟨rfl,rfl,terminal_projection keep side useFinish T x w cur old valid src fuel⟩
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (terminalLayout _ side) (Phase.terminal side) (fun _=>.done)
    TwoCompletionLedger.machine (machine keep) (fun _=>rfl) h hp
  have hbest:=congrFun hp TwoCompletionLedger.best
  change (u bestKey).map id=(TwoCompletionLedger.output useFinish valid c row col b).stk TwoCompletionLedger.best at hbest
  rw [List.map_id,terminal_mask] at hbest
  have hlast:Ticks (TM2.step (machine keep)) 1 ⟨some .done,none,u⟩ ⟨none,none,u⟩:=ticks_one rfl
  exact ⟨n+1,by omega,_,ticks_join hu hlast,rfl,rfl,hbest⟩
end SharpSparseBases.Algorithm.Binary.TwoDirectOuter
