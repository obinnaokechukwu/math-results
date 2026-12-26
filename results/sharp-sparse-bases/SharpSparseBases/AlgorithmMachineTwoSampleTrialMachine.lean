module
public import SharpSparseBases.AlgorithmMachineTwoInitializedPrefix
public import SharpSparseBases.AlgorithmMachineTwoSampleRowJoin
public import SharpSparseBases.AlgorithmMachineTwoTrialEmit

/-! Chained actual direct H2 sample, greedy-row scan, and trial record.
Physical aliases carry the computed prefix and the two computed masks
between child machines. No precomputed sample or selected mask. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoSampleTrialMachine
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoSampleRowSource
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
abbrev Bank:=TwoInitializedPrefix.Bank⊕(TwoSampleRowJoin.Bank⊕TwoTrialEmit.Bank)
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | sample (p:TwoInitializedPrefix.Phase) | row (p:TwoSampleRowJoin.Phase)
  | emit (p:TwoTrialEmit.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def prefixOut:TwoInitializedPrefix.Bank:=TwoInitializedPrefix.slot (.step (.inl TwoPrefixStep.prefixTemplate))
def rowPrefix:TwoSampleRowJoin.Bank:=.inl .prefixWire
def rowOut:TwoSampleRowJoin.Bank:=TwoSampleRowJoin.scanSlot .selected
def colOut:TwoSampleRowJoin.Bank:=TwoSampleRowJoin.scanSlot TwoSampleRowJoin.selectedOwner
def sampleLayout:Layout TwoInitializedPrefix.Alphabet Alphabet:=⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def rowSlot (j:TwoSampleRowJoin.Bank):Bank:=if j=rowPrefix then .inl prefixOut else .inr (.inl j)
def rowLayout:Layout TwoSampleRowJoin.Alphabet Alphabet:=⟨⟨rowSlot,by
  intro a b h
  by_cases ha:a=rowPrefix <;> by_cases hb:b=rowPrefix
  · exact ha.trans hb.symm
  · simp [rowSlot,ha,hb] at h
  · simp [rowSlot,ha,hb] at h
  · simpa [rowSlot,ha,hb] using h⟩,fun _=>Equiv.refl Bool⟩
def emitSlot:TwoTrialEmit.Bank→Bank
  | .row=>rowSlot rowOut | .col=>rowSlot colOut | j=>.inr (.inr j)
def emitLayout:Layout TwoTrialEmit.Alphabet Alphabet:=⟨⟨emitSlot,by
  intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine:Phase→Stmt
  | .sample p=>relocate sampleLayout Phase.sample (fun _=>.row (.prefixMask .next)) (TwoInitializedPrefix.machine p)
  | .row p=>relocate rowLayout Phase.row (fun _=>.emit (.copy false .take)) (TwoSampleRowJoin.machine p)
  | .emit p=>relocate emitLayout Phase.emit (fun _=>.done) (TwoTrialEmit.machine p)
  | .done=>.halt
def owners (a:TwoInitializedPrefix.Bank→List Bool) (s:TwoSampleRowJoin.Bank→List Bool)
    (e:TwoTrialEmit.Bank→List Bool):Bank→List Bool
  | .inl j=>a j
  | .inr (.inl j)=>if j=rowPrefix then [] else s j
  | .inr (.inr j)=>if j=.row ∨ j=.col then [] else e j
def sourceRows (R C N t:ℕ) (I M:List Bool):TwoSampleRowJoin.Bank→List Bool:=
  (TwoSampleRowJoin.input [] R C N t I M).stk
def parkedEmit (tail:List Bool):TwoTrialEmit.Bank→List Bool:=(TwoTrialEmit.input [] [] tail).stk
variable {N R r:ℕ}
def input (T:TwoTable R r N) (k B t:ℕ) (hR:0<R) (hr:0<r) (tail:List Bool):Cfg:=
  ⟨some (.sample (.initial (.generate (.generate true TwoTableLoop.start)))),none,
    owners (TwoInitializedPrefix.input T k B hR hr).stk
      (sourceRows R r N t (DenseRowRead.dense (available T)) (DenseRowRead.markedDense (available T) (marks T)))
      (parkedEmit tail)⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p with
  | sample p=>rw [machine,relocate_calls];exact TwoInitializedPrefix.stack_calls p
  | row p=>rw [machine,relocate_calls];exact (TwoSampleRowJoin.stack_calls p).trans (by decide)
  | emit p=>rw [machine,relocate_calls];exact (TwoTrialEmit.stack_calls p).trans (by decide)
  | done=>decide
theorem row_input_eq (pre:List ℕ) (R C N t:ℕ) (I M:List Bool) (j:TwoSampleRowJoin.Bank) (h:j≠rowPrefix):
    sourceRows R C N t I M j=(TwoSampleRowJoin.input pre R C N t I M).stk j:=by
  cases j with
  | inl j=>cases j with
    | prefixWire=>exact (h rfl).elim
    | set j=>rfl
  | inr j=>rfl

theorem sample_stage (T:TwoTable R r N) (k B t:ℕ) (hR:0<R) (hr:0<r) (tail:List Bool)
    (n:ℕ) (u:TwoInitializedPrefix.Bank→List Bool)
    (h:Ticks (TM2.step TwoInitializedPrefix.machine) n (TwoInitializedPrefix.input T k B hR hr) ⟨none,none,u⟩):
    Ticks (TM2.step machine) n (input T k B t hR hr tail)
      ⟨some (.row (.prefixMask .next)),none,owners u
        (sourceRows R r N t (DenseRowRead.dense (available T)) (DenseRowRead.markedDense (available T) (marks T)))
        (parkedEmit tail)⟩:=by
  have hr':Related sampleLayout Phase.sample (fun _=>.row (.prefixMask .next)) (TwoInitializedPrefix.input T k B hR hr) (input T k B t hR hr tail):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change ((TwoInitializedPrefix.input T k B hR hr).stk j).map id=_;rw [List.map_id]
  obtain ⟨v,hv,hp,hf⟩:=halt_to_next sampleLayout Phase.sample (fun _=>.row (.prefixMask .next)) TwoInitializedPrefix.machine machine (fun _=>rfl) h hr'
  have he:v=owners u (sourceRows R r N t (DenseRowRead.dense (available T)) (DenseRowRead.markedDense (available T) (marks T))) (parkedEmit tail):=by
    funext j;cases j with
    | inl j=>have e:=congrFun hp j;change (v (.inl j)).map id=_ at e;rw [List.map_id] at e;exact e
    | inr j=>exact (hf (.inr j) (by intro k e;change Sum.inr j=Sum.inl k at e;cases e)).trans (by cases j <;> rfl)
  subst v;exact hv
theorem row_stage (pre:List ℕ) (R C N t:ℕ) (I M tail:List Bool) (n:ℕ)
    (u:TwoInitializedPrefix.Bank→List Bool) (s:TwoSampleRowJoin.Bank→List Bool)
    (hu:u prefixOut=PrefixRankAppend.wire pre)
    (h:Ticks (TM2.step TwoSampleRowJoin.machine) n (TwoSampleRowJoin.input pre R C N t I M) ⟨none,none,s⟩):
    ∃ v,Ticks (TM2.step machine) n ⟨some (.row (.prefixMask .next)),none,owners u (sourceRows R C N t I M) (parkedEmit tail)⟩
      ⟨some (.emit (.copy false .take)),none,v⟩ ∧ project rowLayout v=s ∧
      (∀ j,j≠.row→j≠.col→v (emitSlot j)=parkedEmit tail j):=by
  have hr:Related rowLayout Phase.row (fun _=>.emit (.copy false .take))
    (TwoSampleRowJoin.input pre R C N t I M)
    ⟨some (.row (.prefixMask .next)),none,owners u (sourceRows R C N t I M) (parkedEmit tail)⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext j
    change (owners u (sourceRows R C N t I M) (parkedEmit tail) (rowSlot j)).map id=_
    rw [List.map_id]
    by_cases hj:j=rowPrefix
    · subst j;exact hu
    · rw [rowSlot,ite_eq_right hj,owners,ite_eq_right hj]
      exact row_input_eq pre R C N t I M j hj
  obtain ⟨v,hv,hp,hf⟩:=halt_to_next rowLayout Phase.row (fun _=>.emit (.copy false .take))
    TwoSampleRowJoin.machine machine (fun _=>rfl) h hr
  refine ⟨v,hv,hp,?_⟩
  intro j hj hk
  cases j <;> first
  | exact (hj rfl).elim
  | exact (hk rfl).elim
  | apply hf; intro k e;change _=rowSlot k at e;unfold rowSlot at e;split at e <;> cases e
theorem emit_stage (a b tail:List Bool) (v:Bank→List Bool)
    (ha:v (emitSlot .row)=a) (hb:v (emitSlot .col)=b)
    (hf:∀ j,j≠.row→j≠.col→v (emitSlot j)=parkedEmit tail j):
    ∃ u,Ticks (TM2.step machine) (5*(a.length+b.length)+14)
      ⟨some (.emit (.copy false .take)),none,v⟩ ⟨none,none,u⟩ ∧
      u (emitSlot .out)=true::FieldParse.wire (a++b)++tail:=by
  have hr:Related emitLayout Phase.emit (fun _=>.done)
    (TwoTrialEmit.input a b tail) ⟨some (.emit (.copy false .take)),none,v⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext j
    change (v (emitSlot j)).map id=_
    rw [List.map_id]
    cases j <;> first | exact ha | exact hb | exact hf _ (by decide) (by decide)
  obtain ⟨u,hu,hp,_⟩:=halt_to_next emitLayout Phase.emit (fun _=>.done)
    TwoTrialEmit.machine machine (fun _=>rfl) (TwoTrialEmit.encoded a b tail) hr
  refine ⟨u,?_,?_⟩
  · have hlast:TM2.step machine ⟨some .done,none,u⟩=some ⟨none,none,u⟩:=rfl
    simpa [Nat.add_assoc] using ticks_join hu (ticks_one hlast)
  · have e:=congrFun hp TwoTrialEmit.Bank.out;change (u (emitSlot .out)).map id=_ at e;rw [List.map_id] at e;exact e
theorem actual_trial (T:TwoTable R r N) (k B t:ℕ) (hR:0<R) (hr:0<r) (hN:0<N)
    (hk:0<k) (hkb:k≤B) (hbr:B≤r) (tail:List Bool):
    ∃ trial:TwoTrial R r N,directSampleTrial T k B t=some trial ∧
      ∃ n u,Ticks (TM2.step machine) n (input T k B t hR hr tail) ⟨none,none,u⟩ ∧
      u (emitSlot .out)=true::FieldParse.wire (Bitmap.mask trial.box.rows++Bitmap.mask trial.box.last)++tail:=by
  obtain ⟨w,hw,n,u,h1,hu⟩:=TwoInitializedPrefix.actual_sample T k B hR hr hN hk hkb hbr
  let pre:List ℕ:=(List.ofFn w).map Fin.val
  let I:=DenseRowRead.dense (available T)
  let M:=DenseRowRead.markedDense (available T) (marks T)
  let sel:=Bitmap.mask (Finset.univ.image w)
  let U:=selectRows (twoRowCover T w) (t:ℚ)
  let trial:TwoTrial R r N:=⟨twoBox U (Finset.univ.image w),coveredRows (twoRowCover T w) U,gridBoxCost (fun _=>1) 1 (twoBox U (Finset.univ.image w))⟩
  have htrial:directSampleTrial T k B t=some trial:=by simp [directSampleTrial,hw,trial,U]
  have hp:u prefixOut=PrefixRankAppend.wire pre:=by
    simpa [prefixOut,pre,TwoColumnSource.ranks,List.map_ofFn] using hu
  have hA:=sample_stage T k B t hR hr tail n u h1
  obtain ⟨m,hm,s,h2,hs⟩:=TwoSampleRowJoin.actual_sample_rows T w t
  obtain ⟨v,hB,hproj,hf⟩:=row_stage pre R r N t I M tail m u s hp h2
  have hrow:v (emitSlot .row)=Bitmap.mask U:=by
    have e:=congrFun hproj rowOut
    change (v (rowSlot rowOut)).map id=_ at e
    rw [List.map_id] at e
    change v (rowSlot rowOut)=_
    rw [e]
    have g:=congrFun hs GreedyRows.Bank.selected
    change (s (TwoSampleRowJoin.scanSlot .selected)).map id=_ at g
    rw [List.map_id] at g
    exact g
  have hcol:v (emitSlot .col)=sel:=by
    have e:=congrFun hproj colOut
    change (v (rowSlot colOut)).map id=_ at e
    rw [List.map_id] at e
    change v (rowSlot colOut)=_
    rw [e]
    have g:=congrFun hs TwoSampleRowJoin.selectedOwner
    change (s (TwoSampleRowJoin.scanSlot TwoSampleRowJoin.selectedOwner)).map id=_ at g
    rw [List.map_id] at g
    exact g
  obtain ⟨z,hC,hout⟩:=emit_stage (Bitmap.mask U) sel tail v hrow hcol hf
  exact ⟨trial,htrial,_,z,ticks_join (ticks_join hA hB) hC,hout⟩
end SharpSparseBases.Algorithm.Binary.TwoSampleTrialMachine
