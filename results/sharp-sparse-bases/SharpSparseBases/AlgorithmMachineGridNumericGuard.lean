module
public import SharpSparseBases.AlgorithmMachineSampleT0Caps
public import SharpSparseBases.AlgorithmMachineGridBClock
public import SharpSparseBases.AlgorithmMachineGridRTTape
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridNumericGuard
open Turing ConditionalTM2 StackLinker
inductive Bank (d:ℕ)
  | caps (k:SampleT0Caps.Bank d)
  | N | R | zero | one
  | B (k:GridBMachine.Bank)
  | RT (k:GridRT.Bank)
deriving DecidableEq,Fintype
abbrev Alphabet {d:ℕ} (_:Bank d):=Bool
abbrev Reg:=Option Bool
def total {d:ℕ}:Bank d:=.caps (.child .T)
def quota (d:ℕ):Bank d:=.caps (.child (SampleT0.quotaKey d))
def bkN:GridBMachine.Bank:=.inl GridBMachine.Nword
def bkOne:GridBMachine.Bank:=.inl GridBMachine.oneWord
def bkZero:GridBMachine.Bank:=.inl (.ext .zero)
def bkT:GridBMachine.Bank:=.inl (.ext .total)
def bKey {d:ℕ} (k:GridBMachine.Bank):Option (Bank d):=
  if k=bkN then some .N else if k=bkOne then some .one else if k=bkZero then some .zero else if k=bkT then some total else none
def bSlot {d:ℕ} (k:GridBMachine.Bank):Bank d:=(bKey k).getD (.B k)
def bBack {d:ℕ}:Bank d→GridBMachine.Bank
  | .N=>bkN
  | .one=>bkOne
  | .zero=>bkZero
  | .B k=>k
  | _=>bkT
theorem bSlot_inj {d:ℕ}:Function.Injective (@bSlot d):=by
  apply Function.LeftInverse.injective (g:=bBack)
  intro k;unfold bSlot bKey;split_ifs <;> simp_all [bBack,total]
def rtKey {d:ℕ}:GridRT.Bank→Option (Bank d)
  | .R=>some .R | .T=>some total | .zero=>some .zero | _=>none
def rtSlot {d:ℕ} (k:GridRT.Bank):Bank d:=(rtKey k).getD (.RT k)
def rtBack {d:ℕ}:Bank d→GridRT.Bank
  | .R=>.R | .zero=>.zero | .RT k=>k | _=>.T
theorem rtSlot_inj {d:ℕ}:Function.Injective (@rtSlot d):=by
  apply Function.LeftInverse.injective (g:=rtBack)
  intro k;cases k <;> rfl
def bLayout (d:ℕ):Layout GridBMachine.Alphabet (Alphabet (d:=d)):=⟨⟨bSlot,bSlot_inj⟩,fun _=>Equiv.refl Bool⟩
def rtLayout (d:ℕ):Layout GridRT.Alphabet (Alphabet (d:=d)):=⟨⟨rtSlot,rtSlot_inj⟩,fun _=>Equiv.refl Bool⟩
def capsLayout (d:ℕ):Layout (SampleT0Caps.Alphabet d) (Alphabet (d:=d)):=⟨⟨Bank.caps,fun _ _ h=>Bank.caps.inj h⟩,fun _=>Equiv.refl Bool⟩
inductive Phase (d:ℕ)
  | caps (q:SampleT0Caps.Phase d)
  | guard
  | B (q:GridBMachine.Phase)
  | RT (q:GridRT.Phase)
  | done (ok:Bool)
abbrev Cfg (d:ℕ):=TM2.Cfg (Alphabet (d:=d)) (Phase d) Reg
abbrev Stmt (d:ℕ):=TM2.Stmt (Alphabet (d:=d)) (Phase d) Reg
def bStart:GridBMachine.Phase:=.root (.copy false (.copy .take))
def rtStart:GridRT.Phase:=.copy true false .take
noncomputable def machine {d:ℕ}:Phase d→Stmt d
  | .caps q=>relocate (capsLayout d) .caps (fun _=>.guard) (SampleT0Caps.machine q)
  | .guard=>.pop (quota d) (fun _ x=>x)
      (.branch Option.isSome (.push (quota d) (fun _=>true) (.load (fun _=>none) (.goto fun _=>.B bStart))) (.goto fun _=>.done false))
  | .B q=>relocate (bLayout d) .B (fun _=>.RT rtStart) (GridBMachine.machine (4*(d+2)) (GridPrep.sampleA d) q)
  | .RT q=>relocate (rtLayout d) .RT (fun _=>.done true) (GridRT.machine q)
  | .done _=>.halt
def frame {d:ℕ} (z:SampleT0Caps.Bank d→List Bool) (N R zero one:List Bool)
    (bs:GridBMachine.Bank→List Bool) (rs:GridRT.Bank→List Bool):Bank d→List Bool
  | .caps k=>z k
  | .N=>N | .R=>R | .zero=>zero | .one=>one
  | .B k=>if (bKey (d:=d) k).isSome then [] else bs k
  | .RT k=>if (rtKey (d:=d) k).isSome then [] else rs k
def cfg {d:ℕ} (p:Option (Phase d)) (r:Reg) (z:SampleT0Caps.Bank d→List Bool) (N R zero one:List Bool)
    (bs:GridBMachine.Bank→List Bool) (rs:GridRT.Bank→List Bool):Cfg d:=⟨p,r,frame z N R zero one bs rs⟩
def initial {d:ℕ} (w globalN R r A v:ℕ) (b:Fin d→ℕ):Cfg d:=
  cfg (some (.caps (.seed 0))) none (SampleT0Caps.input r A v (2^v) b).stk
    (bits w globalN) (List.replicate R false) (bits w 0) (bits w 1) (fun _=>[]) (fun _=>[])
def Bword {d:ℕ}:Bank d:=.B (.inl GridBMachine.Bword)
def RTword {d:ℕ}:Bank d:=.RT GridRT.RT
theorem liftExact {d:ℕ} {K P:Type} [DecidableEq K] (e:Layout (fun _:K=>Bool) (Alphabet (d:=d))) (tag:P→Phase d) (finish:Reg→Phase d)
    (child:P→TM2.Stmt (fun _:K=>Bool) P Reg) (code:∀p,machine (tag p)=relocate e tag finish (child p))
    {t:ℕ} {u:TM2.Cfg (fun _:K=>Bool) P Reg} {v:Reg} {s:K→List Bool}
    (h:Ticks (TM2.step child) t u ⟨none,v,s⟩) {q:P} {x y:Bank d→List Bool}
    (ha:Related e tag finish u ⟨some (tag q),u.var,x⟩) (hb:project e y=s) (hf:∀j,(∀i,j≠e.slot i)→y j=x j):
    Ticks (TM2.step machine) t ⟨some (tag q),u.var,x⟩ ⟨some (finish v),v,y⟩:=by
  obtain ⟨z,hz,hrel,hfr⟩:=relocate_run e tag finish child machine code h ha
  rcases z with ⟨p,r,stk⟩
  obtain ⟨hp,hr,hpr⟩:=hrel
  change p=some (finish v) at hp;change r=v at hr;subst p;subst r
  have he:stk=y:=by
    classical
    funext j;by_cases hh:∃i,e.slot i=j
    · obtain ⟨i,rfl⟩:=hh
      have h₁:=congrFun hpr i
      have h₂:=congrFun hb i
      change (stk (e.slot i)).map (e.symbols i).symm=s i at h₁
      change (y (e.slot i)).map (e.symbols i).symm=s i at h₂
      have hh:=congrArg (List.map (e.symbols i)) (h₁.trans h₂.symm)
      simpa [List.map_map,Function.comp_def] using hh
    · have hn:∀i,j≠e.slot i:=fun i hi=>hh ⟨i,hi.symm⟩
      exact (hfr j hn).trans (hf j hn).symm
  rw [he] at hz;exact hz
end SharpSparseBases.Algorithm.Binary.GridNumericGuard
