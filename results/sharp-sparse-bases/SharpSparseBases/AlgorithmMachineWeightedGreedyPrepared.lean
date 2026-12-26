module
public import SharpSparseBases.AlgorithmMachineWeightedGreedyFanout
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedGreedyPrepared
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open WeightedGreedyRoute
open SharpSparseBases.Algorithm
open WeightedGreedy
abbrev Bank:=FanBank
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | fan (p:FanPhase) | greedy (p:GreedyBox.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def fanLayout:Layout (@FiniteFanout.Alphabet GreedyBox.Bank (Fintype.card Source)) Alphabet:=
  ⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl Bool⟩
def childLayout:Layout GreedyBox.Alphabet Alphabet:=
  ⟨⟨FiniteFanout.Bank.child,fun _ _ h=>FiniteFanout.Bank.child.inj h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine:Phase→Stmt
 | .fan p=>relocate fanLayout Phase.fan (fun _=>.greedy (.mask .next)) (fanMachine p)
 | .greedy p=>relocate childLayout Phase.greedy (fun _=>.done) (GreedyBox.machine p)
 | .done=>.halt
noncomputable def input (w:Source→List Bool):Cfg:=
  ⟨some (.fan fanStart),none,FiniteFanout.owners (fun _=>[]) (inputs w)⟩
noncomputable def ready (w:Source→List Bool):Cfg:=
  ⟨some (.greedy (.mask .next)),none,FiniteFanout.owners (w ∘ route) (inputs w)⟩
noncomputable def output (w:Source→List Bool) (r:Register) (s:GreedyBox.Bank→List Bool):Cfg:=
  ⟨none,r,FiniteFanout.owners s (inputs w)⟩
theorem fan_run (w:Source→List Bool):Ticks (TM2.step machine) (fanPrice w) (input w) (ready w):=by
  have hr:Related fanLayout Phase.fan (fun _=>.greedy (.mask .next))
      (FiniteFanout.cfg (some fanStart) none (fun _=>[]) (inputs w)) (input w):=by
    refine ⟨rfl,rfl,?_⟩;funext b
    change ((input w).stk b).map id=(input w).stk b
    exact List.map_id _
  obtain ⟨s,h,hp,_⟩:=halt_to_next fanLayout Phase.fan (fun _=>.greedy (.mask .next))
    fanMachine machine (fun _=>rfl) (fan_exact w) hr
  have he:s=(ready w).stk:=by
    funext b;have e:=congrFun hp b
    change (s b).map id=_ at e
    simpa [ready,FiniteFanout.cfg] using e
  rw [he] at h;exact h
theorem greedy_run (w:Source→List Bool) (n:ℕ) (r:Register) (s:GreedyBox.Bank→List Bool)
    (h:Ticks (TM2.step GreedyBox.machine) n ⟨some (.mask .next),none,w∘route⟩ ⟨none,r,s⟩):
    Ticks (TM2.step machine) (n+1) (ready w) (output w r s):=by
  have hr:Related childLayout Phase.greedy (fun _=>.done) ⟨some (.mask .next),none,w∘route⟩ (ready w):=by
    refine ⟨rfl,rfl,?_⟩;funext b
    change (w (route b)).map id=w (route b);simp
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next childLayout Phase.greedy (fun _=>.done)
    GreedyBox.machine machine (fun _=>rfl) h hr
  have he:u=(output w r s).stk:=by
    funext b;cases b with
    | child b=>have e:=congrFun hp b;change (u (.child b)).map id=s b at e;simpa [output,FiniteFanout.owners] using e
    | work=>apply hf;intro q;change FiniteFanout.Bank.work≠FiniteFanout.Bank.child q;simp
    | source i=>apply hf;intro q;change FiniteFanout.Bank.source i≠FiniteFanout.Bank.child q;simp
  rw [he] at hu
  have hlast:TM2.step machine ⟨some .done,r,(output w r s).stk⟩=some (output w r s):=rfl
  exact ticks_join hu (ticks_one hlast)
variable {R C N B d:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
omit [∀i,Fintype (Z i)] in
theorem encoded_source (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (hN:0<N) (word:List (ColumnToken B N)) (hword:word.length=B)
    (t:ℕ) (order:∀i,List (Z i)) (mid:∀i,Finset (Z i)):
    let Y:=decodeWord hN word
    let rows:=selectRows (fun x=>rowCover (I x) (marks x) Y) (t:ℚ)
    let box:GridBox R N Z:=⟨rows,mid,Finset.univ.image Y⟩
    let m:=GreedyBox.middleMask order mid
    let pre:=PrefixSelect.ranks word
    let w:=source R C N t (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (PrefixRankAppend.wire pre) m
    ∃ n≤fanPrice w+GreedyBox.price R C N t pre m.length+1,∃ s:GreedyBox.Bank→List Bool,∃ r:Register,
      Ticks (TM2.step machine) n (input w) (output w r s) ∧
      s .out=Recount.sourceRow (GreedyBox.canonicalOrder order) box:=by
  intro Y rows box m pre w
  obtain ⟨n,hn,z,h,hz,hout⟩:=GreedyBox.encoded_source I marks Y t order mid
  have e:GreedyBox.sampleRanks Y=pre:=ranks_decode hN word hword
  rw [e] at hn h
  have he:w ∘ route=(GreedyBox.input R C N t (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) pre m).stk:=funext (route_exact R C N t _ _ pre m)
  have h':Ticks (TM2.step GreedyBox.machine) n ⟨some (.mask .next),none,w∘route⟩ ⟨none,z.var,z.stk⟩:=by
    have hz':z=⟨none,z.var,z.stk⟩:=by cases z;simp_all
    rw [he,←hz'];exact h
  change n≤GreedyBox.price R C N t pre m.length at hn
  exact ⟨fanPrice w+(n+1),by omega,z.stk,z.var,ticks_join (fan_run w) (greedy_run w n z.var z.stk h'),hout⟩
end SharpSparseBases.Algorithm.Binary.WeightedGreedyPrepared
