module
public import SharpSparseBases.AlgorithmMachineCompare
public import SharpSparseBases.AlgorithmMachinePacket

/-! Actual ratio order by cross-products, using two independently owned
schoolbook multipliers, physical product interleaving, then ripple compare.
The positive denominators are mathematical inputs, not free arithmetic
on the finite transition labels. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RatioCompare
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler StackLinker
open CountedTapeShuttle (TapeCfg)

inductive Bank
  | mul (right:Bool) (b:MultiplicationTM2.Bank)
  | work | packet | out
deriving DecidableEq, Repr, Fintype
inductive Phase
  | mul (right:Bool) (p:MultiplicationTM2.Phase)
  | pack (p:Packet.Phase) | cmp (p:Compare.Phase) | done
deriving DecidableEq, Repr
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register

def mulLayout (side:Bool):Layout MultiplicationTM2.Alphabet Alphabet :=
  ⟨⟨Bank.mul side,fun _ _ h=>(Bank.mul.inj h).2⟩,fun _=>Equiv.refl Bool⟩
def mulInit : MultiplicationTM2.Phase :=
  (.initRead,.done)
def mulFinish (side:Bool) (_:Register):Phase :=
  if side then .pack .first else .mul true mulInit
def packSlot : Packet.Bank→Bank
  | .x=>.mul false .accumulator | .y=>.mul true .accumulator | .work=>.work | .out=>.packet
def packLayout : Layout Packet.Alphabet Alphabet :=
  ⟨⟨packSlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def cmpSlot : Compare.Bank→Bank
  | .input=>.packet | .out=>.out
def cmpLayout : Layout Compare.Alphabet Alphabet :=
  ⟨⟨cmpSlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩

def machine : Phase→Stmt
  | .mul side p=>relocate (mulLayout side) (Phase.mul side) (mulFinish side) (MultiplicationTM2.machine p)
  | .pack p=>relocate packLayout Phase.pack (fun _=>.cmp (.left false)) (Packet.machine p)
  | .cmp p=>relocate cmpLayout Phase.cmp (fun _=>.done) (Compare.machine p)
  | .done=>.halt

def mulStart (w x y:ℕ):MultiplicationTM2.Source :=
  MultiplicationMachine.start (bits w x).reverse (bits w y)
def mulEnd (w x y:ℕ):MultiplicationTM2.Source :=
  ⟨.done,[],bits w y,bits w (x*y),[],[],MultiplicationMachine.cleanInner⟩

def owners (l r:∀ b,List (MultiplicationTM2.Alphabet b)) (work packet out:List Bool) : ∀ k:Bank,List (Alphabet k)
  | .mul false b=>l b | .mul true b=>r b
  | .work=>work | .packet=>packet | .out=>out
def input (w a b c d:ℕ):Cfg :=
  ⟨some (.mul false mulInit),none,owners (MultiplicationTM2.bank (mulStart w a d))
    (MultiplicationTM2.bank (mulStart w c b)) [] [] []⟩

def terminalOwners (w a b c d : ℕ) (t:Bool) : ∀ k:Bank,List (Alphabet k) :=
  owners (Function.update (MultiplicationTM2.bank (mulEnd w a d)) .accumulator [])
    (Function.update (MultiplicationTM2.bank (mulEnd w c b)) .accumulator []) [] [] [t]

theorem stack_calls (p:Phase):stackCalls (machine p)≤3 := by
  cases p with
  | mul side p=>rw [machine,relocate_calls]; exact (MultiplicationTM2.stack_calls p).trans (by decide)
  | pack p=>rw [machine,relocate_calls];exact Packet.stack_calls p
  | cmp p=>rw [machine,relocate_calls];exact (Compare.stack_calls p).trans (by decide)
  | done=>decide

theorem encoded_ratio (w a b c d:ℕ)
    (ha:a<2^w) (hb:b<2^w) (hc:c<2^w) (hd:d<2^w)
    (had:a*d<2^w) (hcb:c*b<2^w) :
    ∃ n≤40*w^2+40*w+15,
      Ticks (TM2.step machine) n (input w a b c d)
        ⟨none,none,terminalOwners w a b c d (decide (a*d≤c*b))⟩ := by
  let l:=MultiplicationTM2.bank (mulStart w a d)
  let r:=MultiplicationTM2.bank (mulStart w c b)
  let L:=MultiplicationTM2.bank (mulEnd w a d)
  let R:=MultiplicationTM2.bank (mulEnd w c b)
  obtain ⟨n,hn,v,ht⟩:=MultiplicationTM2.encoded_product w a d ha hd had none
  have hrel:Related (mulLayout false) (Phase.mul false) (mulFinish false)
      (MultiplicationTM2.active (mulStart w a d) none) (input w a b c d) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change (l k).map id=l k
    simp
  obtain ⟨s,hs,hview,hframe⟩:=halt_to_next (mulLayout false) (Phase.mul false) (mulFinish false)
    MultiplicationTM2.machine machine (fun _=>rfl) ht hrel
  have hs' : s=owners L r [] [] [] := by
    funext k
    cases k with
    | mul side k=>
      cases side
      · have he:=congrFun hview k
        change (s (.mul false k)).map id=L k at he
        simpa [owners] using he
      · exact hframe _ (by intro j h;cases h)
    | work=>exact hframe _ (by intro j h;cases h)
    | packet=>exact hframe _ (by intro j h;cases h)
    | out=>exact hframe _ (by intro j h;cases h)
  rw [hs'] at hs
  obtain ⟨m,hm,z,hr⟩:=MultiplicationTM2.encoded_product w c b hc hb hcb v
  have hrel':Related (mulLayout true) (Phase.mul true) (mulFinish true)
      (MultiplicationTM2.active (mulStart w c b) v)
      ⟨some (mulFinish false v),v,owners L r [] [] []⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change (r k).map id=r k
    simp
  obtain ⟨t,ht',hview',hframe'⟩:=halt_to_next (mulLayout true) (Phase.mul true) (mulFinish true)
    MultiplicationTM2.machine machine (fun _=>rfl) hr hrel'
  have ht'' : t=owners L R [] [] [] := by
    funext k
    cases k with
    | mul side k=>
      cases side
      · exact hframe' _ (by intro j h;cases h)
      · have he:=congrFun hview' k
        change (t (.mul true k)).map id=R k at he
        simpa [owners] using he
    | work=>exact hframe' _ (by intro j h;cases h)
    | packet=>exact hframe' _ (by intro j h;cases h)
    | out=>exact hframe' _ (by intro j h;cases h)
  rw [ht''] at ht'
  let packet:=ConditionalMachine.interleave (bits w (a*d)) (bits w (c*b))
  let L':=Function.update L MultiplicationTM2.Bank.accumulator []
  let R':=Function.update R MultiplicationTM2.Bank.accumulator []
  have hp:=Packet.packet_run (bits w (a*d)) (bits w (c*b)) (by simp [bits_length]) z
  have hrelp:Related packLayout Phase.pack (fun _=>.cmp (.left false))
      (Packet.cfg (some .first) z (bits w (a*d)) (bits w (c*b)) [] [])
      ⟨some (mulFinish true z),z,owners L R [] [] []⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k <;> simp [project,packLayout,packSlot,Packet.cfg,Packet.owners,L,R,owners,mulEnd,MultiplicationTM2.bank]
  obtain ⟨u,hu,hpv,hpf⟩:=halt_to_next packLayout Phase.pack (fun _=>.cmp (.left false))
    Packet.machine machine (fun _=>rfl) hp hrelp
  have hu' : u=owners L' R' [] packet [] := by
    funext k
    cases k with
    | mul side k=>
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
  have hcRun:=Compare.encoded_compare w (a*d) (c*b) had hcb
  have hrelc:Related cmpLayout Phase.cmp (fun _=>.done)
      (Compare.cfg (some (.left false)) none packet [])
      ⟨some (.cmp (.left false)),none,owners L' R' [] packet []⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k <;> simp [project,cmpLayout,cmpSlot,Compare.cfg,Compare.owners,owners]
  obtain ⟨q,hq,hcv,hcf⟩:=halt_to_next cmpLayout Phase.cmp (fun _=>.done)
    Compare.machine machine (fun _=>rfl) hcRun hrelc
  have hq' : q=terminalOwners w a b c d (decide (a*d≤c*b)) := by
    funext k
    cases k with
    | packet=>
      have he:=congrFun hcv Compare.Bank.input
      simpa [project,cmpLayout,cmpSlot,Compare.cfg,Compare.owners,terminalOwners,owners] using he
    | out=>
      have he:=congrFun hcv Compare.Bank.out
      simpa [project,cmpLayout,cmpSlot,Compare.cfg,Compare.owners,terminalOwners,owners] using he
    | work=>exact hcf _ (by intro j;cases j <;> decide)
    | mul side k=>
      have hh:=hcf (.mul side k) (by intro j;cases j <;> simp [cmpLayout,cmpSlot])
      cases side <;> simpa [terminalOwners,owners,L',R',L,R] using hh
  rw [hq'] at hq
  have hhalt : TM2.step machine ⟨some .done,none,terminalOwners w a b c d (decide (a*d≤c*b))⟩=
      some ⟨none,none,terminalOwners w a b c d (decide (a*d≤c*b))⟩ := rfl
  have hfull:=ticks_join (ticks_join (ticks_join (ticks_join hs ht') hu) hq) (ticks_one hhalt)
  exact ⟨_,by simp [bits_length] at *;omega,hfull⟩

/-- Positive denominator rational order is exactly the tested cross-product order. -/
theorem ratio_le_iff (a b c d:ℕ) (hb:0<b) (hd:0<d) :
    (a:ℚ)/b≤(c:ℚ)/d ↔ a*d≤c*b := by
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hd)]
  exact_mod_cast Iff.rfl

end SharpSparseBases.Algorithm.Binary.RatioCompare
