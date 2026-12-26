module
public import SharpSparseBases.AlgorithmMachineTwoWidthPreserve
public import SharpSparseBases.AlgorithmMachineTwoLibraryFanout

/-! Width arithmetic runs directly on shared original unary dimension
owners, and writes the three actual template widths into the exact
physical library banks. All other source data is framed. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoRawWidthAlias
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
open TwoLibraryOps TwoLibraryFanout
abbrev WBank:=TwoWidthCircuit.Bank
abbrev LBank:=TwoLibraryFanout.Bank
abbrev Bank:=WBank⊕LBank
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | width (p:TwoWidthCircuit.Phase) | trial (p:TwoLibraryFanout.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def shared (i:Fin TwoWidthCircuit.S):Option TwoFrameLibrary.Base:=
  if i.val=4 then some .zeroN else if i.val=5 then some .zeroB else if i.val=6 then some .zeroR else if i.val=7 then some .zeroC
  else if i.val=11 then some .zeroW else if i.val=16 then some .zeroV else if i.val=18 then some .pad else none
def back (j:TwoFrameLibrary.Base):Option (Fin TwoWidthCircuit.S):=
  match j with
  | .zeroN=>some 4 | .zeroB=>some 5 | .zeroR=>some 6 | .zeroC=>some 7
  | .zeroW=>some 11 | .zeroV=>some 16 | .pad=>some 18
  | _=>none
theorem shared_back (i:Fin TwoWidthCircuit.S) (j:TwoFrameLibrary.Base) (h:shared i=some j):back j=some i:=by
  fin_cases i <;> norm_num [shared] at h <;> subst j <;> rfl
def widthSlot (j:WBank):Bank:=
  match j with
  | .source i=>match shared i with | some b=>.inr (.inl (base b)) | none=>.inl j
  | _=>.inl j
theorem width_injective:Function.Injective widthSlot:=by
  intro a b h
  cases a with
  | child a=>cases b with
    | child b=>exact Sum.inl.inj h
    | work=>cases h
    | source i=>cases hi:shared i <;> simp [widthSlot,hi] at h
  | work=>cases b with
    | child b=>cases h
    | work=>rfl
    | source i=>cases hi:shared i <;> simp [widthSlot,hi] at h
  | source i=>cases b with
    | child b=>cases hi:shared i <;> simp [widthSlot,hi] at h
    | work=>cases hi:shared i <;> simp [widthSlot,hi] at h
    | source j=>
      unfold widthSlot at h
      cases hi:shared i <;> cases hj:shared j <;> rw [hi,hj] at h
      · exact Sum.inl.inj h
      · cases h
      · cases h
      · have e:=Sum.inl.inj (TwoLibraryOps.Bank.data.inj (Sum.inl.inj (Sum.inr.inj h)))
        have h1:=shared_back i _ hi
        have h2:=shared_back j _ hj
        rw [e,h2] at h1
        exact congrArg FiniteFanout.Bank.source (Option.some.inj h1).symm
def widthLayout:Layout (@UnaryHornerCircuit.Alphabet TwoWidthCircuit.S) Alphabet:=
  ⟨⟨widthSlot,width_injective⟩,fun _=>Equiv.refl Bool⟩
def trialLayout:Layout TwoLibraryFanout.Alphabet Alphabet:=⟨⟨Sum.inr,fun _ _ h=>Sum.inr.inj h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine:Phase→Stmt
  | .width p=>relocate widthLayout Phase.width (fun _=>.trial (.prep (TwoLibraryProgram.entry TwoLibrarySource.ops 0))) (TwoWidthCircuit.machine p)
  | .trial p=>relocate trialLayout Phase.trial (fun _=>.done) (TwoLibraryFanout.machine p)
  | .done=>.halt
def parkedWidth (w:WBank→List Bool):WBank→List Bool
  | .source i=>if (shared i).isSome then [] else w (.source i)
  | j=>w j
def rawLib (N R r B k t:ℕ) (tab I M out:List Bool):TwoLibraryOps.Bank→List Bool:=
  fun j=>if j=base .zeroW ∨ j=base .zeroV ∨ j=base .pad then [] else TwoLibrarySource.input N R r B k t tab I M out j
def owners (w:WBank→List Bool) (lib:TwoLibraryOps.Bank→List Bool):Bank→List Bool
  | .inl j=>parkedWidth w j
  | .inr j=>TwoLibraryFanout.owners lib (fun _=>[]) j
def input (N R r B k t:ℕ) (tab I M out:List Bool):Cfg:=
  ⟨some (.width (UnaryHornerCircuit.entry (L:=TwoWidthCircuit.L) 0)),none,
    owners (TwoWidthCircuit.input N B R r).stk (rawLib N R r B k t tab I M out)⟩
def prepared (N R r B k t:ℕ) (tab I M out:List Bool):Cfg:=
  ⟨some (.trial (.prep (TwoLibraryProgram.entry TwoLibrarySource.ops 0))),none,
    owners (TwoWidthCircuit.output N B R r).stk (TwoLibrarySource.input N R r B k t tab I M out)⟩
theorem circuit_calls (p:TwoWidthCircuit.Phase):stackCalls (TwoWidthCircuit.machine p)≤5:=by
  cases p with
  | gate i q=>
    rw [TwoWidthCircuit.machine,UnaryHornerCircuit.machine,relocate_calls]
    cases q with
    | copy q=>rw [UnaryHornerGate.machine,relocate_calls];exact (FiniteFanout.calls _ _ _ q).trans (by decide)
    | «calc» q=>rw [UnaryHornerGate.machine,relocate_calls];exact (LocalUnaryAddress.stack_calls q).trans (by decide)
    | drain q=>rw [UnaryHornerGate.machine,relocate_calls];exact (FiniteDrain.stack_calls _ q).trans (by decide)
    | done=>simp [UnaryHornerGate.machine,stackCalls]
  | done=>decide
theorem calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p with
  | width p=>rw [machine,relocate_calls];exact circuit_calls p
  | trial p=>rw [machine,relocate_calls];exact TwoLibraryFanout.calls p
  | done=>decide
theorem initial_project (N R r B k t:ℕ) (tab I M out:List Bool):
    project widthLayout (input N R r B k t tab I M out).stk=(TwoWidthCircuit.input N B R r).stk:=by
  funext j
  change ((input N R r B k t tab I M out).stk (widthSlot j)).map id=(TwoWidthCircuit.input N B R r).stk j
  rw [List.map_id]
  cases j with
  | child j=>rfl
  | work=>rfl
  | source i=>fin_cases i <;> rfl
theorem final_project (N R r B k t:ℕ) (tab I M out:List Bool):
    project widthLayout (prepared N R r B k t tab I M out).stk=(TwoWidthCircuit.output N B R r).stk:=by
  obtain ⟨hW,hV,hP⟩:=TwoWidthCircuit.output_words N B R r
  have hN:=TwoWidthCircuit.input_preserved N B R r 4 (by decide)
  have hB:=TwoWidthCircuit.input_preserved N B R r 5 (by decide)
  have hR:=TwoWidthCircuit.input_preserved N B R r 6 (by decide)
  have hr:=TwoWidthCircuit.input_preserved N B R r 7 (by decide)
  funext j
  change ((prepared N R r B k t tab I M out).stk (widthSlot j)).map id=(TwoWidthCircuit.output N B R r).stk j
  rw [List.map_id]
  cases j with
  | child j=>rfl
  | work=>rfl
  | source i=>fin_cases i <;> first | rfl | exact hN.symm | exact hB.symm | exact hR.symm | exact hr.symm | exact hW.symm | exact hV.symm | exact hP.symm
theorem prepared_frame (N R r B k t:ℕ) (tab I M out:List Bool) (j:Bank)
    (hj:∀ a,j≠widthSlot a):
    (prepared N R r B k t tab I M out).stk j=(input N R r B k t tab I M out).stk j:=by
  cases j with
  | inl q=>cases q with
    | source i=>cases h:shared i with
      | none=>exact (hj (.source i) (by simp [widthSlot,h])).elim
      | some j=>simp [prepared,input,owners,parkedWidth,h]
    | child q=>exact (hj (.child q) rfl).elim
    | work=>exact (hj .work rfl).elim
  | inr q=>cases q with
    | inr q=>cases q <;> rfl
    | inl q=>by_cases e:q=base .zeroW ∨ q=base .zeroV ∨ q=base .pad
             · rcases e with rfl|rfl|rfl
               · exact (hj (.source 11) rfl).elim
               · exact (hj (.source 16) rfl).elim
               · exact (hj (.source 18) rfl).elim
             · simp [prepared,input,owners,TwoLibraryFanout.owners,rawLib,e]
theorem width_stage (N R r B k t:ℕ) (tab I M out:List Bool):
    Ticks (TM2.step machine) (UnaryHornerCircuit.priceFrom TwoWidthCircuit.gates 0 (TwoWidthCircuit.values N B R r))
      (input N R r B k t tab I M out) (prepared N R r B k t tab I M out):=by
  have h:=TwoWidthCircuit.encoded N B R r
  have hr:Related widthLayout Phase.width (fun _=>.trial (.prep (TwoLibraryProgram.entry TwoLibrarySource.ops 0)))
      (TwoWidthCircuit.input N B R r) (input N R r B k t tab I M out):=
    ⟨rfl,rfl,initial_project N R r B k t tab I M out⟩
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next widthLayout Phase.width
      (fun _=>.trial (.prep (TwoLibraryProgram.entry TwoLibrarySource.ops 0)))
      TwoWidthCircuit.machine machine (fun _=>rfl) h hr
  have he:u=(prepared N R r B k t tab I M out).stk:=by
    funext j;by_cases hj:∃ a,j=widthSlot a
    · obtain ⟨a,rfl⟩:=hj
      have h1:=congrFun hp a
      have h2 : ((prepared N R r B k t tab I M out).stk (widthSlot a)).map id=(TwoWidthCircuit.output N B R r).stk a := congrFun (final_project N R r B k t tab I M out) a
      change (u (widthSlot a)).map id=_ at h1
      change ((prepared N R r B k t tab I M out).stk (widthSlot a)).map id=_ at h2
      simp only [List.map_id] at h1 h2
      exact h1.trans h2.symm
    · rw [hf j (fun a e=>hj ⟨a,e⟩)]
      exact (prepared_frame N R r B k t tab I M out j (fun a e=>hj ⟨a,e⟩)).symm
  subst u;exact hu
end SharpSparseBases.Algorithm.Binary.TwoRawWidthAlias
