module
public import SharpSparseBases.AlgorithmMachineRawSmallPrep
public import SharpSparseBases.AlgorithmMachineAuxiliaryCostState
import Mathlib.Tactic

/-! Raw source auxiliary branch through actual cost-state preparation.
All original/retained occurrence and residual/current masks remain in
their physical owners; only the actual unary axis counts and W are
aliased into the cost child. Large size-only branch bypasses cost and
alphabet expansion completely. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawAuxiliaryReady
open Turing StackLinker Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
inductive Bank (h:ℕ) | raw (k:RawSmallPrep.Bank h) | cost (k:AuxiliaryCostState.Bank h)
deriving DecidableEq,Repr,Fintype
inductive Phase (h:ℕ) | raw (q:RawSmallPrep.Phase h) | cost (q:AuxiliaryCostState.Phase h) | done (large:Bool)
deriving DecidableEq,Repr
noncomputable section
deriving instance Fintype for Phase
end
instance (h:ℕ):Inhabited (Phase h):=⟨.done false⟩
abbrev Alphabet (h:ℕ) (_:Bank h):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (h:ℕ):=TM2.Cfg (Alphabet h) (Phase h) Register
abbrev Stmt (h:ℕ):=TM2.Stmt (Alphabet h) (Phase h) Register
variable {h:ℕ}
def rawLayout (h:ℕ):Layout (RawSmallPrep.Alphabet h) (Alphabet h):=
  ⟨⟨Bank.raw,fun _ _ e=>Bank.raw.inj e⟩,fun _=>Equiv.refl Bool⟩
def costSlot:AuxiliaryCostState.Bank h→Bank h
  | .axis i=>.raw (RawSmallPrep.maskSlot (.axis i))
  | .weight=>.raw (RawSmallPrep.weightSlot (.aux .word))
  | k=>.cost k
def costBack:Bank h→AuxiliaryCostState.Bank h
  | .raw (.expand (.unary i))=>if hi : (0 : ℕ) < i.val then .axis ⟨i.val-1,by omega⟩ else .weights
  | .raw (.weight (.aux .word))=>.weight
  | .cost k=>k
  | _=>.weights
theorem cost_inverse :Function.LeftInverse (costBack (h:=h)) costSlot:=by
  intro k
  cases k with
  | axis i=>simp [costBack,costSlot,RawSmallPrep.maskSlot,RawSmallPrep.axisIndex]
  | _=>rfl
def costLayout (h:ℕ):Layout (AuxiliaryCostState.Alphabet h) (Alphabet h):=
  ⟨⟨costSlot,cost_inverse.injective⟩,fun _=>Equiv.refl Bool⟩
def finishRaw (r:Register):Phase h:=if r.getD false then .done true else .cost (.seed (.field (.read true)))
def machine :Phase h→Stmt h
  | .raw q=>relocate (rawLayout h) Phase.raw finishRaw (RawSmallPrep.machine q)
  | .cost q=>relocate (costLayout h) Phase.cost (fun _=>.done false) (AuxiliaryCostState.machine q)
  | .done _=>.halt
def input (w N m:ℕ) (sizes:Fin h→ℕ) (rs:List SparseRepresentatives.Request):Cfg h:=
  ⟨some (.raw (.guard (.header (RawHeader.phaseAt (h+2) 0)))),none,fun
    | .raw k=>(RawSmallPrep.input w N m sizes rs).stk k | .cost _=>[]⟩

theorem costRun (sizes:Fin h→ℕ) (w W:ℕ) (hw:0<w) (s:Bank h→List Bool)
    (hinput:∀ k,s (costSlot k)=(AuxiliaryCostState.input sizes w W).stk k):
    ∃ t,Ticks (TM2.step machine) (AuxiliaryCostState.price sizes w W)
      ⟨some (.cost (.seed (.field (.read true)))),none,s⟩
      ⟨some (.done false),none,t⟩ ∧
      (∀ k,t (costSlot k)=(AuxiliaryCostState.output sizes w W).stk k) ∧
      (∀ j,(∀ k,j≠costSlot k)→t j=s j):=by
  obtain ⟨t,ht,hp,hf⟩:=halt_to_next (costLayout h) Phase.cost (fun _=>.done false)
    AuxiliaryCostState.machine machine (fun _=>rfl) (AuxiliaryCostState.encoded sizes w W hw)
    (b:=⟨some (.cost (.seed (.field (.read true)))),none,s⟩)
    (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];exact hinput k)
  refine ⟨t,ht,?_,hf⟩
  intro k;have hh:=congrFun hp k;change List.map id (t (costSlot k))=_ at hh;rw [List.map_id] at hh;exact hh

theorem encoded_small (w N m:ℕ) (hw:0<w) (hN:2≤N) (hn:N<2^w) (hl:Nat.log 2 N<2^w)
    (hm:0<m) (hmb:m<2^w) (hpow:m^(2*h)<2^w) (ha:2*AuxiliaryWeightMachine.num h N<2^w) (hb:AuxiliaryWeightMachine.den h m<2^w)
    (sizes:Fin h→ℕ) (hsize:∀i,sizes i≤N) (hmN:m≤N) (hsmall:N≤m^(2*h))
    (rs:List SparseExpand.Request) (hr:∀ a∈SparseExpand.decodeRequests rs,∀ b∈a,b.length=h):
    let W:=Algorithm.auxiliaryWeight h N m
    ∃ n≤RawSmallPrep.smallClock w N m sizes rs+AuxiliaryCostState.price sizes w W+1,∃ z,
      Ticks (TM2.step machine) n (input w N m sizes rs) ⟨none,none,z⟩ ∧
      z (.raw (RawSmallPrep.incidenceSlot (.expand .output)))=Recount.recountWire (SparseExpand.decodeRequests rs) ∧
      z (.raw (RawSmallPrep.incidenceSlot (.thin .output)))=ThinScan.outputWire (SparseExpand.decodeRequests rs) ∧
      (∀ k,z (.raw (RawSmallPrep.maskSlot k))=(InitialMasks.output sizes m).stk k) ∧
      (∀ k,z (costSlot k)=(AuxiliaryCostState.output sizes w W).stk k):=by
  intro W
  obtain ⟨n,hn',s,hs,hW,hO,hR,hM⟩:=RawSmallPrep.encoded_small w N m hw hN hn hl hm hmb hpow ha hb sizes hsize hmN hsmall rs hr
  obtain ⟨a,hA,hp,hf⟩:=halt_to_next (rawLayout h) Phase.raw finishRaw RawSmallPrep.machine machine (fun _=>rfl)
    hs (b:=input w N m sizes rs)
    (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl)
  have eq (k:RawSmallPrep.Bank h):a (.raw k)=s k:=by
    have hh:=congrFun hp k;change List.map id (a (.raw k))=s k at hh;rw [List.map_id] at hh;exact hh
  have hCost:∀ k,a (costSlot k)=(AuxiliaryCostState.input sizes w W).stk k:=by
    intro k
    cases k with
    | axis i=>exact (eq _).trans (hM (.axis i))
    | weight=>exact (eq _).trans hW
    | _=>exact hf _ (fun j e=>by cases e)
  obtain ⟨b,hB,bP,bF⟩:=costRun sizes w W hw a hCost
  have hStop:Ticks (TM2.step machine) 1 (⟨some (.done false),none,b⟩:Cfg h) ⟨none,none,b⟩:=ticks_one rfl
  refine ⟨n+AuxiliaryCostState.price sizes w W+1,by omega,b,
    ticks_join (ticks_join hA hB) hStop,?_,?_,?_,bP⟩
  · exact (bF _ (fun j e=>by cases j <;> cases e)).trans ((eq _).trans hO)
  · exact (bF _ (fun j e=>by cases j <;> cases e)).trans ((eq _).trans hR)
  · intro k
    cases k with
    | axis i=>exact bP (.axis i)
    | targets=>
      have he:b (.raw (RawSmallPrep.maskSlot .targets))=a (.raw (RawSmallPrep.maskSlot .targets)):=by
        apply bF
        intro k e
        cases k with
        | axis i=>exact (RawSmallPrep.axis_target_ne i) (ExpandFields.Bank.unary.inj (RawSmallPrep.Bank.expand.inj (Bank.raw.inj e.symm)))
        | _=>cases e
      exact he.trans ((eq _).trans (hM .targets))
    | _=>exact (bF _ (fun j e=>by cases j <;> cases e)).trans ((eq _).trans (hM _))

theorem encoded_large (w N m:ℕ) (hw:0<w) (hn:N<2^w) (hm:0<m) (hmb:m<2^w) (hpow:m^(2*h)<2^w)
    (sizes:Fin h→ℕ) (rs:List SparseRepresentatives.Request) (hlarge:m^(2*h)<N):
    ∃ n≤RawHeader.costFrom (RawSmallPrep.headerFields w N m sizes) 0+1+(2*w+5)+1+SparseFallback.clock w h rs+3,∃ z,
      Ticks (TM2.step machine) n (input w N m sizes rs) ⟨none,some true,z⟩ ∧
      z (.raw (.guard (RawGuard.guardSlot (.reps .output))))=(SparseRepresentatives.output rs).stk .output ∧
      (∀ k,z (.cost k)=[]):=by
  obtain ⟨n,hn',s,hs,hp,hf⟩:=RawSmallPrep.encoded_large w N m hw hn hm hmb hpow sizes rs hlarge
  obtain ⟨z,hz,hzP,hzF⟩:=halt_to_next (rawLayout h) Phase.raw finishRaw RawSmallPrep.machine machine (fun _=>rfl)
    hs (b:=input w N m sizes rs) (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl)
  have he:z (.raw (.guard (RawGuard.guardSlot (.reps .output))))=
      s (.guard (RawGuard.guardSlot (.reps .output))):=by
    have hh:=congrFun hzP (RawSmallPrep.Bank.guard (RawGuard.guardSlot (.reps .output)))
    change List.map id _=_ at hh;rw [List.map_id] at hh;exact hh
  have hl:Ticks (TM2.step machine) 1 (⟨some (.done true),some true,z⟩:Cfg h) ⟨none,some true,z⟩:=ticks_one rfl
  exact ⟨n+1,by omega,z,ticks_join hz hl,he.trans hp,fun k=>hzF _ (fun j e=>by cases e)⟩


theorem stack_calls (p:Phase h):stackCalls (machine p)≤2*h+4:=by
  cases p with
  | raw q=>rw [machine,relocate_calls];exact RawSmallPrep.stack_calls q
  | cost q=>rw [machine,relocate_calls];exact (AuxiliaryCostState.stack_calls q).trans (by omega)
  | done b=>simp [machine,stackCalls]
private theorem stmt_support (q:Stmt h):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (h:ℕ):∃ S,TM1.Supports (tr (@machine h)) S:=by
  have H:TM2.Supports (@machine h) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ H⟩
theorem input_bound (w N m:ℕ) (sizes:Fin h→ℕ) (rs:List SparseRepresentatives.Request):
    Bounded (input w N m sizes rs).stk (RawSmallPrep.size w N m sizes rs):=by
  intro k
  cases k with
  | raw k=>exact RawSmallPrep.input_bound w N m sizes rs k
  | cost k=>simp [input]
def smallPrice (h S w m:ℕ):ℕ:=
  RawSmallPrep.smallPrice h S w m+AuxiliaryCostState.polyPrice h (h*m^(2*h)+w)+1
theorem polyPrice_mono (h:ℕ) {S T:ℕ} (he:S≤T):
    AuxiliaryCostState.polyPrice h S≤AuxiliaryCostState.polyPrice h T:=by unfold AuxiliaryCostState.polyPrice;gcongr
theorem smallPrice_mono {S w m w' m':ℕ} (hw:w≤w') (hm:m≤m'):
    smallPrice h S w m≤smallPrice h S w' m':=by
  have h1:=RawSmallPrep.smallPrice_mono (h:=h) (S:=S) hw hm
  have h2: h*m^(2*h)+w≤h*(m')^(2*h)+w':=by gcongr
  have h3:=polyPrice_mono h h2
  unfold smallPrice
  omega
def bitClock (h S:ℕ):ℕ:=let n:=smallPrice h S S S;n*(1+(2*h+4)*(2*(S+(2*h+4)*n)+3))

theorem encoded_small_bit_time (w N:ℕ) (hw:0<w) (hN:2≤N) (hn:N<2^w) (hl:Nat.log 2 N<2^w)
    (rs:List SparseExpand.Request) (hm:0<rs.length) (hmb:rs.length<2^w) (hpow:rs.length^(2*h)<2^w)
    (ha:2*AuxiliaryWeightMachine.num h N<2^w) (hb:AuxiliaryWeightMachine.den h rs.length<2^w)
    (sizes:Fin h→ℕ) (hsize:∀i,sizes i≤N) (hmN:rs.length≤N) (hsmall:N≤rs.length^(2*h))
    (hr:∀ a∈SparseExpand.decodeRequests rs,∀ b∈a,b.length=h)
    (hrank:∀ r∈rs,∀ c∈r,∀ b∈c,value b≤h*N):
    let S:=RawSmallPrep.size w N rs.length sizes rs
    let W:=Algorithm.auxiliaryWeight h N rs.length
    ∃ z:TapeCfg (Alphabet h) (Phase h) Register,∃ t≤bitClock h S,∃ stk,
      TrCfg (⟨none,none,stk⟩:Cfg h) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape S (input w N rs.length sizes rs)) z ∧
      stk (.raw (RawSmallPrep.incidenceSlot (.expand .output)))=Recount.recountWire (SparseExpand.decodeRequests rs) ∧
      stk (.raw (RawSmallPrep.incidenceSlot (.thin .output)))=ThinScan.outputWire (SparseExpand.decodeRequests rs) ∧
      (∀ k,stk (.raw (RawSmallPrep.maskSlot k))=(InitialMasks.output sizes rs.length).stk k) ∧
      (∀ k,stk (costSlot k)=(AuxiliaryCostState.output sizes w W).stk k):=by
  intro S W
  obtain ⟨n,hn',s,hT,hO,hR,hM,hC⟩:=encoded_small w N rs.length hw hN hn hl hm hmb hpow ha hb sizes hsize hmN hsmall rs hr
  have hRaw:=RawSmallPrep.small_clock_bound w N rs.length sizes hsize hsmall rs hrank
  have hc:=AuxiliaryCostState.price_bound sizes w W
  have hSum:=RawSmallPrep.size_sum_bound sizes (rs.length^(2*h)) (fun i=>(hsize i).trans hsmall)
  have hFrame:AuxiliaryCostState.size sizes w≤h*rs.length^(2*h)+w:=by unfold AuxiliaryCostState.size;omega
  have hCost:=hc.trans (polyPrice_mono h hFrame)
  have hwS:w≤S:=RawSmallPrep.width_le_size w N rs.length sizes rs
  have hmS:rs.length≤S:=by
    unfold S RawSmallPrep.size RawGuard.size
    have hq:=RawSmallPrep.request_count_le rs
    omega
  have h1:n≤smallPrice h S w rs.length:=hn'.trans (Nat.add_le_add_right (Nat.add_le_add hRaw hCost) 1)
  have h2:=h1.trans (smallPrice_mono (h:=h) (S:=S) hwS hmS)
  have hB:=input_bound w N rs.length sizes rs
  obtain ⟨z,t,ht,hrel,hRun⟩:=translate_run machine hT (packedTape_related _ _ hB) _ (2*h+4) hB stack_calls
  refine ⟨z,t,ht.trans ?_,s,hrel,hRun,hO,hR,hM,hC⟩
  dsimp [bitClock]
  rw [Nat.mul_comm n (2*h+4)]
  gcongr


def largeBitClock (h S:ℕ):ℕ:=
  let n:=RawSmallPrep.largePrice h S+1
  n*(1+(2*h+4)*(2*(S+(2*h+4)*n)+3))
theorem encoded_large_bit_time (w N:ℕ) (hw:0<w) (hn:N<2^w)
    (rs:List SparseRepresentatives.Request) (hm:0<rs.length) (hmb:rs.length<2^w)
    (hpow:rs.length^(2*h)<2^w) (sizes:Fin h→ℕ) (hlarge:rs.length^(2*h)<N):
    let S:=RawSmallPrep.size w N rs.length sizes rs
    ∃ z:TapeCfg (Alphabet h) (Phase h) Register,∃ t≤largeBitClock h S,∃ stk,
      TrCfg (⟨none,some true,stk⟩:Cfg h) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape S (input w N rs.length sizes rs)) z ∧
      stk (.raw (.guard (RawGuard.guardSlot (.reps .output))))=(SparseRepresentatives.output rs).stk .output ∧
      (∀ k,stk (.cost k)=[]):=by
  intro S
  obtain ⟨n,hn',s,hT,hP,hF⟩:=encoded_large w N rs.length hw hn hm hmb hpow sizes rs hlarge
  have hB:=input_bound w N rs.length sizes rs
  have hHeader:=RawHeader.header_cost (RawSmallPrep.headerFields w N rs.length sizes)
  have hN':n≤RawGuard.price S w h+2:=by
    unfold S RawSmallPrep.size RawGuard.size RawGuard.price
    unfold SparseFallback.clock at hn'
    omega
  have hW:w≤S:=RawSmallPrep.width_le_size w N rs.length sizes rs
  have hPriceMono:RawGuard.price S w h≤RawGuard.price S S h:=by
    unfold RawGuard.price FixedPower.clock FixedPower.roundClock
    gcongr
  have hPrice:RawGuard.price S w h+2≤RawSmallPrep.largePrice h S+1:=by unfold RawSmallPrep.largePrice;omega
  have hC:=hN'.trans hPrice
  obtain ⟨z,t,ht,hrel,hRun⟩:=translate_run machine hT (packedTape_related _ _ hB) _ (2*h+4) hB stack_calls
  refine ⟨z,t,ht.trans ?_,s,hrel,hRun,hP,hF⟩
  dsimp [largeBitClock]
  rw [Nat.mul_comm n (2*h+4)]
  gcongr
end SharpSparseBases.Algorithm.Binary.RawAuxiliaryReady
