module
public import SharpSparseBases.AlgorithmMachineFiniteFanout
public import SharpSparseBases.AlgorithmMachineBoxConcat
public import SharpSparseBases.AlgorithmMachineWeightSource
public import SharpSparseBases.AlgorithmMachineGreedyBoxSource
import Mathlib.Tactic
/-! Compute cleared pivot base cost from actual selected row/mid masks
and the original per-label raw cleared-weight wire. All retained masks
and weights are physically copied; no cost oracle or numerical reset. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotBaseDot
open SharpSparseBases.Algorithm WeightedGreedy
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Core | box (b:BoxConcat.Bank) | scan (b:WeightScan.Bank)
deriving DecidableEq,Repr,Fintype
abbrev Bank:=FiniteFanout.Bank Core 4
inductive Phase | setup (p:FiniteFanout.Phase 4) | box (p:BoxConcat.Phase) | scan (p:WeightScan.Phase) | done
deriving DecidableEq,Repr
abbrev Alphabet:=@FiniteFanout.Alphabet Core 4
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
abbrev Store:=Bank→List Bool
def slots:Fin 4→Core:=![.box (.part 0),.box (.part 1),.box (.part 2),.scan .stream]
theorem slots_inj:Function.Injective slots:=by decide
def setupMachine:=FiniteFanout.machine slots slots_inj (id:Fin 4→Fin 4)
def setupLayout:Layout Alphabet Alphabet:=⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl Bool⟩
def boxLayout:Layout BoxConcat.Alphabet Alphabet:=⟨⟨fun b=>.child (.box b),by intro a b h;cases h;rfl⟩,fun _=>Equiv.refl Bool⟩
def scanSlot:WeightScan.Bank→Bank
  | .mask=>.child (.box .out) | b=>.child (.scan b)
def scanLayout:Layout WeightScan.Alphabet Alphabet:=
  ⟨⟨scanSlot,by intro a b h;cases a <;> cases b <;> simp_all [scanSlot]⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .setup p=>relocate setupLayout Phase.setup (fun _=>.box (.take 2 .move)) (setupMachine p)
  | .box p=>relocate boxLayout Phase.box (fun _=>.scan .next) (BoxConcat.machine p)
  | .scan p=>relocate scanLayout Phase.scan (fun _=>.done) (WeightScan.machine p)
  | .done=>.halt
def cfg (p:Option Phase) (r:Register) (s:Store):Cfg:=⟨p,r,s⟩
def initial (w:ℕ):Core→List Bool | .scan .running=>bits w 0 | _=>[]
def source (row mid last weight:List Bool):Fin 4→List Bool:=![row,mid,last,weight]
def ready (w:ℕ) (row mid last weight:List Bool):Store:=
  FiniteFanout.owners (initial w) (source row mid last weight)
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | setup p=>rw [machine,relocate_calls];exact FiniteFanout.calls _ _ _ _
  | box p=>rw [machine,relocate_calls];exact (BoxConcat.stack_calls p).trans (by decide)
  | scan p=>rw [machine,relocate_calls];exact WeightScan.stack_calls p
  | done=>decide
theorem childRun {K P:Type} [DecidableEq K]
    (e:Layout (fun _:K=>Bool) Alphabet) (tag:P→Phase) (finish:Register→Phase)
    (child:P→TM2.Stmt (fun _:K=>Bool) P Register)
    (code:∀p,machine (tag p)=relocate e tag finish (child p))
    (sym:∀k,e.symbols k=Equiv.refl Bool)
    {n} {p:P} {r v:Register} {a b:K→List Bool} {s:Store}
    (h:Ticks (TM2.step child) n ⟨some p,r,a⟩ ⟨none,v,b⟩)
    (ha:Related e tag finish ⟨some p,r,a⟩ (cfg (some (tag p)) r s)):
    ∃t:Store,Ticks (TM2.step machine) n (cfg (some (tag p)) r s) (cfg (some (finish v)) v t) ∧
      (∀k,t (e.slot k)=b k) ∧ (∀j,(∀k,j≠e.slot k)→t j=s j):=by
  obtain ⟨t,ht,hp,hf⟩:=halt_to_next e tag finish child machine code h ha
  refine ⟨t,ht,?_,hf⟩
  intro k
  have H:=congrFun hp k
  change List.map (e.symbols k).symm _=_ at H
  rw [sym] at H
  simpa using H
def setupPrice (src:Fin 4→List Bool):ℕ:=LocalRouteCopy.priceFrom id 0 src+1
theorem encoded_base (w:ℕ) (row mid last:List Bool) (weights:List ℕ)
    (hlen:(row++mid++last).length=weights.length) (h:WeightScan.dot (row++mid++last) weights<2^w):
    let src:=source row mid last (WeightScan.rawWeights w weights)
    ∃t≤setupPrice src+2*(row.length+mid.length+last.length)+13+WeightScan.clock w weights.length+1,∃out:Cfg,
      Ticks (TM2.step machine) t
        (cfg (some (.setup (.run (LocalRouteCopy.firstPhase 4)))) none (ready w row mid last (WeightScan.rawWeights w weights))) out ∧
      out.l=none ∧ out.stk (.child (.scan .running))=bits w (WeightScan.dot (row++mid++last) weights) ∧
      ∀i,out.stk (.source i)=src i:=by
  intro src
  obtain ⟨z,h0,hl,hv,hD,hF,hS,hW⟩:=FiniteFanout.encoded_active slots slots_inj (id:Fin 4→Fin 4)
    (initial w) src (by decide) (by intro i;fin_cases i <;> rfl)
  rcases z with ⟨q,r,a⟩;change q=some .done at hl;change r=none at hv;subst q;subst r
  have hhalt:TM2.step setupMachine ⟨some .done,none,a⟩=some ⟨none,none,a⟩:=rfl
  have hsetup:=ticks_join h0 (ticks_one hhalt)
  have hr0:Related setupLayout Phase.setup (fun _=>.box (.take 2 .move))
      (FiniteFanout.cfg (some (.run (LocalRouteCopy.firstPhase 4))) none (initial w) src)
      (cfg (some (.setup (.run (LocalRouteCopy.firstPhase 4)))) none (ready w row mid last (WeightScan.rawWeights w weights))):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl
  obtain ⟨a1,r1,p1,f1⟩:=childRun setupLayout Phase.setup (fun _=>.box (.take 2 .move)) setupMachine (fun _=>rfl) (fun _=>rfl) hsetup hr0
  change Ticks (TM2.step machine) (setupPrice src) (cfg (some (.setup (.run (LocalRouteCopy.firstPhase 4)))) none (ready w row mid last (WeightScan.rawWeights w weights))) (cfg (some (.box (.take 2 .move))) none a1) at r1
  have hbox:=BoxConcat.encoded row mid last none
  have hr1:Related boxLayout Phase.box (fun _=>.scan .next) (BoxConcat.input row mid last none) (cfg (some (.box (.take 2 .move))) none a1):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id]
    cases k with
    | part i=>
      fin_cases i
      · exact (p1 _).trans (hD 0)
      · exact (p1 _).trans (hD 1)
      · exact (p1 _).trans (hD 2)
    | _=>exact (p1 _).trans (hF _ (by intro j;fin_cases j <;> decide))
  obtain ⟨a2,r2,p2,f2⟩:=childRun boxLayout Phase.box (fun _=>.scan .next) BoxConcat.machine (fun _=>rfl) (fun _=>rfl) hbox hr1
  obtain ⟨n,hn,hscan⟩:=WeightScan.encoded_dot w (row++mid++last) weights hlen h
  have hr2:Related scanLayout Phase.scan (fun _=>.done)
    (WeightScan.cfg (some .next) none (row++mid++last) [] (WeightScan.rawWeights w weights) [] (bits w 0) [])
    (cfg (some (.scan .next)) none a2):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id]
    cases k with
    | mask=>exact p2 .out
    | stream=>exact (f2 _ (by intro j h;cases h)).trans ((p1 _).trans (hD 3))
    | _=>exact (f2 _ (by intro j h;cases h)).trans ((p1 _).trans (hF _ (by intro j;fin_cases j <;> decide)))
  obtain ⟨a3,r3,p3,f3⟩:=childRun scanLayout Phase.scan (fun _=>.done) WeightScan.machine (fun _=>rfl) (fun _=>rfl) hscan hr2
  have hh:TM2.step machine (cfg (some .done) none a3)=some (cfg none none a3):=rfl
  refine ⟨_,?_,_,ticks_join (ticks_join (ticks_join r1 r2) r3) (ticks_one hh),rfl,p3 .running,?_⟩
  · rw [hlen] at hn
    unfold setupPrice;omega
  · intro i;exact (f3 _ (by intro j;cases j <;> simp [scanLayout,scanSlot])).trans ((f2 _ (by intro j h;cases h)).trans ((p1 _).trans (hS i)))
end SharpSparseBases.Algorithm.Binary.PivotBaseDot
