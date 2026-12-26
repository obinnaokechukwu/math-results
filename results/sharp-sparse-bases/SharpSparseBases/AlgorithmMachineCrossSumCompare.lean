module
public import SharpSparseBases.AlgorithmMachineCompare
public import SharpSparseBases.AlgorithmMachineAddPair

/-! Actual cross-sum comparison of two cleared signed scores.
The four operands are consumed via physical ripple sums and comparison;
the output bit tests a−b ≤ c−d. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CrossSumCompare
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler StackLinker
open CountedTapeShuttle (TapeCfg)

inductive Bank
  | add (right:Bool) (b:AddPair.Bank)
  | work | packet | out
deriving DecidableEq, Repr, Fintype
inductive Phase
  | add (right:Bool) (p:AddPair.Phase)
  | pack (p:Packet.Phase) | cmp (p:Compare.Phase) | done
deriving DecidableEq, Repr
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register

def addLayout (side:Bool):Layout AddPair.Alphabet Alphabet :=
  ⟨⟨Bank.add side,fun _ _ h=>(Bank.add.inj h).2⟩,fun _=>Equiv.refl Bool⟩
def addInit : AddPair.Phase := .pack .first
def addFinish (side:Bool) (_:Register):Phase :=
  if side then .pack .first else .add true addInit
def packSlot : Packet.Bank→Bank
  | .x=>.add false .out | .y=>.add true .out | .work=>.work | .out=>.packet
def packLayout : Layout Packet.Alphabet Alphabet :=
  ⟨⟨packSlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def cmpSlot : Compare.Bank→Bank
  | .input=>.packet | .out=>.out
def cmpLayout : Layout Compare.Alphabet Alphabet :=
  ⟨⟨cmpSlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩

def machine : Phase→Stmt
  | .add side p=>relocate (addLayout side) (Phase.add side) (addFinish side) (AddPair.machine p)
  | .pack p=>relocate packLayout Phase.pack (fun _=>.cmp (.left false)) (Packet.machine p)
  | .cmp p=>relocate cmpLayout Phase.cmp (fun _=>.done) (Compare.machine p)
  | .done=>.halt

def owners (l r:∀ b,List (AddPair.Alphabet b)) (work packet out:List Bool) : ∀ k:Bank,List (Alphabet k)
  | .add false b=>l b | .add true b=>r b
  | .work=>work | .packet=>packet | .out=>out
def input (w a b c d:ℕ):Cfg :=
  ⟨some (.add false addInit),none,owners (AddPair.input w a d none).stk
    (AddPair.input w c b none).stk [] [] []⟩

def terminalOwners (w a b c d : ℕ) (t:Bool) : ∀ k:Bank,List (Alphabet k) :=
  owners (Function.update (AddPair.output w (a+d) none).stk .out [])
    (Function.update (AddPair.output w (c+b) none).stk .out []) [] [] [t]

theorem stack_calls (p:Phase):stackCalls (machine p)≤3 := by
  cases p with
  | add side p=>rw [machine,relocate_calls]; exact AddPair.stack_calls p
  | pack p=>rw [machine,relocate_calls];exact Packet.stack_calls p
  | cmp p=>rw [machine,relocate_calls];exact (Compare.stack_calls p).trans (by decide)
  | done=>decide

theorem encoded_compare (w a b c d:ℕ)
    (had:a+d<2^w) (hcb:c+b<2^w) :
    ∃ n≤24*w+21,
      Ticks (TM2.step machine) n (input w a b c d)
        ⟨none,none,terminalOwners w a b c d (decide (a+d≤c+b))⟩ := by
  let l:=(AddPair.input w a d none).stk
  let r:=(AddPair.input w c b none).stk
  let L:=(AddPair.output w (a+d) none).stk
  let R:=(AddPair.output w (c+b) none).stk
  obtain ⟨n,hn,v,ht⟩:=AddPair.encoded w a d had none
  have hrel:Related (addLayout false) (Phase.add false) (addFinish false)
      (AddPair.input w a d none) (input w a b c d) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change (l k).map id=l k
    simp
  obtain ⟨s,hs,hview,hframe⟩:=halt_to_next (addLayout false) (Phase.add false) (addFinish false)
    AddPair.machine machine (fun _=>rfl) ht hrel
  have hs' : s=owners L r [] [] [] := by
    funext k
    cases k with
    | add side k=>
      cases side
      · have he:=congrFun hview k
        change (s (.add false k)).map id=L k at he
        simpa [owners] using he
      · exact hframe _ (by intro j h;cases h)
    | work=>exact hframe _ (by intro j h;cases h)
    | packet=>exact hframe _ (by intro j h;cases h)
    | out=>exact hframe _ (by intro j h;cases h)
  rw [hs'] at hs
  obtain ⟨m,hm,z,hr⟩:=AddPair.encoded w c b hcb v
  have hrel':Related (addLayout true) (Phase.add true) (addFinish true)
      (AddPair.input w c b v)
      ⟨some (addFinish false v),v,owners L r [] [] []⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change (r k).map id=r k
    simp
  obtain ⟨t,ht',hview',hframe'⟩:=halt_to_next (addLayout true) (Phase.add true) (addFinish true)
    AddPair.machine machine (fun _=>rfl) hr hrel'
  have ht'' : t=owners L R [] [] [] := by
    funext k
    cases k with
    | add side k=>
      cases side
      · exact hframe' _ (by intro j h;cases h)
      · have he:=congrFun hview' k
        change (t (.add true k)).map id=R k at he
        simpa [owners] using he
    | work=>exact hframe' _ (by intro j h;cases h)
    | packet=>exact hframe' _ (by intro j h;cases h)
    | out=>exact hframe' _ (by intro j h;cases h)
  rw [ht''] at ht'
  let packet:=ConditionalMachine.interleave (bits w (a+d)) (bits w (c+b))
  let L':=Function.update L AddPair.Bank.out []
  let R':=Function.update R AddPair.Bank.out []
  have hp:=Packet.packet_run (bits w (a+d)) (bits w (c+b)) (by simp [bits_length]) z
  have hrelp:Related packLayout Phase.pack (fun _=>.cmp (.left false))
      (Packet.cfg (some .first) z (bits w (a+d)) (bits w (c+b)) [] [])
      ⟨some (addFinish true z),z,owners L R [] [] []⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k <;> simp [project,packLayout,packSlot,Packet.cfg,Packet.owners,L,R,owners,AddPair.output,AddPair.owners]
  obtain ⟨u,hu,hpv,hpf⟩:=halt_to_next packLayout Phase.pack (fun _=>.cmp (.left false))
    Packet.machine machine (fun _=>rfl) hp hrelp
  have hu' : u=owners L' R' [] packet [] := by
    funext k
    cases k with
    | add side k=>
      cases side <;> cases k <;>
        first
        | have he:=congrFun hpv Packet.Bank.x; simpa [project,packLayout,packSlot,Packet.cfg,Packet.owners,owners,L'] using he
        | have he:=congrFun hpv Packet.Bank.y; simpa [project,packLayout,packSlot,Packet.cfg,Packet.owners,owners,R'] using he
        | simpa [owners,L',R',Function.update] using hpf _ (by intro j;cases j <;> simp [packLayout,packSlot])
    | work=>
      have he:=congrFun hpv Packet.Bank.work
      simpa [project,packLayout,packSlot,Packet.cfg,Packet.owners,owners] using he
    | packet=>
      have he:=congrFun hpv Packet.Bank.out
      simpa [project,packLayout,packSlot,Packet.cfg,Packet.owners,owners,packet] using he
    | out=>exact hpf _ (by intro j;cases j <;> decide)
  rw [hu'] at hu
  have hcRun:=Compare.encoded_compare w (a+d) (c+b) had hcb
  have hrelc:Related cmpLayout Phase.cmp (fun _=>.done)
      (Compare.cfg (some (.left false)) none packet [])
      ⟨some (.cmp (.left false)),none,owners L' R' [] packet []⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k <;> simp [project,cmpLayout,cmpSlot,Compare.cfg,Compare.owners,owners]
  obtain ⟨q,hq,hcv,hcf⟩:=halt_to_next cmpLayout Phase.cmp (fun _=>.done)
    Compare.machine machine (fun _=>rfl) hcRun hrelc
  have hq' : q=terminalOwners w a b c d (decide (a+d≤c+b)) := by
    funext k
    cases k with
    | packet=>
      have he:=congrFun hcv Compare.Bank.input
      simpa [project,cmpLayout,cmpSlot,Compare.cfg,Compare.owners,terminalOwners,owners] using he
    | out=>
      have he:=congrFun hcv Compare.Bank.out
      simpa [project,cmpLayout,cmpSlot,Compare.cfg,Compare.owners,terminalOwners,owners] using he
    | work=>exact hcf _ (by intro j;cases j <;> decide)
    | add side k=>
      have hh:=hcf (.add side k) (by intro j;cases j <;> simp [cmpLayout,cmpSlot])
      cases side <;> simpa [terminalOwners,owners,L',R',L,R] using hh
  rw [hq'] at hq
  have hhalt : TM2.step machine ⟨some .done,none,terminalOwners w a b c d (decide (a+d≤c+b))⟩=
      some ⟨none,none,terminalOwners w a b c d (decide (a+d≤c+b))⟩ := rfl
  have hfull:=ticks_join (ticks_join (ticks_join (ticks_join hs ht') hu) hq) (ticks_one hhalt)
  exact ⟨_,by simp [bits_length] at *;omega,hfull⟩

end SharpSparseBases.Algorithm.Binary.CrossSumCompare
