module
public import SharpSparseBases.AlgorithmMachineDescriptorInitialFanout
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorInitialPreparedRun
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join)
open DescriptorInitialPair
open SharpSparseBases.Algorithm
abbrev Bank:=FanBank
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | fan (p:FanPhase) | pair (p:DescriptorInitialPair.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def fanLayout:Layout (@FiniteFanout.Alphabet DescriptorInitialPair.Bank (Fintype.card Source)) Alphabet:=
  ⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl Bool⟩
def pairLayout:Layout DescriptorInitialPair.Alphabet Alphabet:=
  ⟨⟨FiniteFanout.Bank.child,fun _ _ h=>FiniteFanout.Bank.child.inj h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine (g k:ℕ):Phase→Stmt
 | .fan p=>relocate fanLayout Phase.fan (fun _=>.pair (.j jPhase)) (fanMachine p)
 | .pair p=>relocate pairLayout Phase.pair (fun _=>.done) (DescriptorInitialPair.machine (jMachine g k) DescriptorInitialTerms.kMachine kPhase p)
 | .done=>.halt
noncomputable def input (w:Source→List Bool):Cfg:=
  ⟨some (.fan fanStart),none,FiniteFanout.owners (fun _=>[]) (inputs w)⟩
noncomputable def ready (w:Source→List Bool):Cfg:=
  ⟨some (.pair (.j jPhase)),none,FiniteFanout.owners (w ∘ inputRoute) (inputs w)⟩
noncomputable def output (w:Source→List Bool) (jp:Bool) (s:DescriptorInitialPair.Bank→List Bool):Cfg:=
  ⟨none,some jp,FiniteFanout.owners s (inputs w)⟩
theorem fan_run (g k:ℕ) (w:Source→List Bool):
    Ticks (TM2.step (machine g k)) (fanPrice w) (input w) (ready w):=by
  have hr:Related fanLayout Phase.fan (fun _=>.pair (.j jPhase))
      (FiniteFanout.cfg (some fanStart) none (fun _=>[]) (inputs w)) (input w):=by
    refine ⟨rfl,rfl,?_⟩;funext b
    change ((input w).stk b).map id=(input w).stk b
    exact List.map_id _
  obtain ⟨s,h,hp,_⟩:=halt_to_next fanLayout Phase.fan (fun _=>.pair (.j jPhase))
    fanMachine (machine g k) (fun _=>rfl) (fan_exact w) hr
  have he:s=(ready w).stk:=by
    funext b;have e:=congrFun hp b
    change (s b).map id=_ at e
    simpa [ready,FiniteFanout.cfg] using e
  rw [he] at h;exact h
theorem pair_run (g k:ℕ) (w:Source→List Bool) (jp:Bool) (n:ℕ) (s:DescriptorInitialPair.Bank→List Bool)
    (h:Ticks (TM2.step (DescriptorInitialPair.machine (jMachine g k) DescriptorInitialTerms.kMachine kPhase)) n
      (DescriptorInitialPair.cfg (some (.j jPhase)) none (w ∘ inputRoute)) (DescriptorInitialPair.cfg none (some jp) s)):
    Ticks (TM2.step (machine g k)) (n+1) (ready w) (output w jp s):=by
  have hr:Related pairLayout Phase.pair (fun _=>.done)
      (DescriptorInitialPair.cfg (some (.j jPhase)) none (w ∘ inputRoute)) (ready w):=by
    refine ⟨rfl,rfl,?_⟩;funext b
    change (w (inputRoute b)).map id=w (inputRoute b);simp
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next pairLayout Phase.pair (fun _=>.done)
    (DescriptorInitialPair.machine (jMachine g k) DescriptorInitialTerms.kMachine kPhase) (machine g k) (fun _=>rfl) h hr
  have he:u=(output w jp s).stk:=by
    funext b;cases b with
    | child b=>have e:=congrFun hp b;change (u (.child b)).map id=s b at e;simpa [output,FiniteFanout.owners] using e
    | work=>apply hf;intro q;change FiniteFanout.Bank.work≠FiniteFanout.Bank.child q;simp
    | source i=>apply hf;intro q;change FiniteFanout.Bank.source i≠FiniteFanout.Bank.child q;simp
  rw [he] at hu
  have hlast:TM2.step (machine g k) ⟨some .done,some jp,(output w jp s).stk⟩=some (output w jp s):=rfl
  exact ticks_join hu (ConditionalTM2.ticks_one hlast)
theorem encoded {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (g k:ℕ)
    (hy:y.val=0) (hc:c.val=0) (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d.val=0)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X):
    let V:=RawScoreLoop.initialWidth R C N B g k
    let J:=WeightedIntegerScore.Jnum B g k I marks
    let K:=(WeightedIntegerScore.Knum B k I marks).natAbs
    let w:=sourceWords I marks y c g k hR hP hK
    ∃ n≤fanPrice w+priceJ X I marks g k hR hP+priceK (B:=B) X I marks g k hK+20*V^2+18*V+14,
      ∃ s:DescriptorInitialPair.Bank→List Bool,
      Ticks (TM2.step (machine g k)) n (input w) (output w (decide (0≤J)) s) ∧
      s jOwner=(bits V J.natAbs).reverse ∧ s commonOwner=(bits V (2*(K*(g*k)))).reverse:=by
  intro V J K w
  obtain ⟨n,hn,s,h,hJ,hKword⟩:=DescriptorInitialPair.encoded_source X I marks y c i j a d g k
    hy hc hi hj ha hd hR hP hK hRX hCX hNX hX
  have he:w ∘ inputRoute=(initial I marks y c g k hR hP hK).stk:=funext (inputRoute_exact I marks y c g k hR hP hK)
  have h':Ticks (TM2.step (DescriptorInitialPair.machine (jMachine g k) DescriptorInitialTerms.kMachine kPhase)) n
      (DescriptorInitialPair.cfg (some (.j jPhase)) none (w ∘ inputRoute)) (DescriptorInitialPair.cfg none (some (decide (0≤J))) s):=by
    rw [he];exact h
  change n≤priceJ X I marks g k hR hP+priceK (B:=B) X I marks g k hK+20*V^2+18*V+13 at hn
  exact ⟨fanPrice w+(n+1),by omega,s,ticks_join (fan_run g k w) (pair_run g k w _ n s h'),hJ,hKword⟩
end SharpSparseBases.Algorithm.Binary.DescriptorInitialPreparedRun
