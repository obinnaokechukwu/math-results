module
public import SharpSparseBases.AlgorithmMachineLocalAddressChain
public import SharpSparseBases.AlgorithmMachineLocalGridMembership
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LocalAddressLookup
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank (K:ℕ) | addr (k:LocalAddressChain.Bank K) | data | width | work | reversed | out
deriving DecidableEq, Fintype, Repr
inductive Phase (K:ℕ) | address (q:LocalAddressChain.Phase K) | launch | read (b:Bool) (q:RowLookup.Phase) | done
deriving DecidableEq, Fintype, Repr
abbrev Alphabet {K:ℕ} (_:Bank K):Type:=Bool
abbrev Reg:=Option Bool
abbrev Stmt (K:ℕ):=TM2.Stmt (Alphabet (K:=K)) (Phase K) Reg
abbrev Cfg (K:ℕ):=TM2.Cfg (Alphabet (K:=K)) (Phase K) Reg

def addrLayout (K:ℕ):Layout (LocalAddressChain.Alphabet (K:=K)) (Alphabet (K:=K)) where
  slot:=⟨.addr,fun _ _ h=>Bank.addr.inj h⟩
  symbols:=fun _=>Equiv.refl Bool

def lookupSlot {K:ℕ} (b:Bool):RowLookup.Bank→Bank K
  | .data=>.data | .skip=>.addr (.acc b) | .width=>.width
  | .work=>.work | .reversed=>.reversed | .out=>.out

def lookupLayout (K:ℕ) (b:Bool):Layout RowLookup.Alphabet (Alphabet (K:=K)) where
  slot:=⟨lookupSlot b,by intro x y h; cases x <;> cases y <;> simp_all [lookupSlot]⟩
  symbols:=fun _=>Equiv.refl Bool

def addrMachine {K:ℕ}:LocalAddressChain.Phase K→LocalAddressChain.Stmt K
  | .done b=>.load (fun _=>some b) .halt
  | .run i b q=>LocalAddressChain.machine (.run i b q)
  | .bound i b=>LocalAddressChain.machine (.bound i b)

def machine {K:ℕ}:Phase K→Stmt K
  | .address q=>relocate (addrLayout K) .address (fun _=>.launch) (addrMachine q)
  | .launch=>.push .width (fun _=>false) (.branch (fun r=>r.getD false)
      (.load (fun _=>none) (.goto fun _=>.read true .seek))
      (.load (fun _=>none) (.goto fun _=>.read false .seek)))
  | .read b q=>relocate (lookupLayout K b) (.read b) (fun _=>.done) (RowLookup.machine q)
  | .done=>.halt

-- The literal address-chain trace ends at its done label, so no old halt
-- is executed when linking to the actual one-bit table reader.
theorem address_prefix_run {K:ℕ} {n:ℕ} {s z:LocalAddressChain.Cfg K}
    (h:Ticks (TM2.step LocalAddressChain.machine) n s z)
    (hz:z.l.isSome) :
    Ticks (TM2.step addrMachine) n s z := by
  induction h with
  | nil=>exact .nil _
  | @cons n a b z h ht ih=>
    have hb:b.l.isSome:=by
      cases ht with
      | nil=>exact hz
      | cons hh _=>
        rcases b with ⟨l,r,t⟩
        cases l <;> simp_all [TM2.step]
    apply Ticks.cons _ (ih hz)
    rcases a with ⟨l,r,t⟩
    cases l with
    | none=>simp [TM2.step] at h
    | some q=>
      cases q with
      | run i b q=>exact h
      | bound i b=>exact h
      | done b=>
        simp [TM2.step,TM2.stepAux,LocalAddressChain.machine] at h
        subst_vars
        simp at hb

theorem stack_calls {K:ℕ} (q:Phase K):stackCalls (machine q)≤4:=by
  cases q with
  | address q=>
    cases q with
    | run i b q=>simp only [machine,relocate_calls,addrMachine];exact (LocalAddressChain.stack_calls _).trans (by decide)
    | bound i b=>simp only [machine,relocate_calls,addrMachine];exact (LocalAddressChain.stack_calls _).trans (by decide)
    | done=>simp [machine,stackCalls,addrMachine,relocate]
  | launch=>simp [machine,stackCalls]
  | read b q=>simp only [machine,relocate_calls];exact RowLookup.stack_calls q
  | done=>simp [machine,stackCalls]

def owners {K:ℕ} (b:Bool) (p:ℕ) (rad digit:Fin K→ℕ) (data width out:List Bool):
    Bank K→List Bool
  | .addr k=>LocalAddressChain.owners b p rad digit k
  | .data=>data | .width=>width | .work=>[] | .reversed=>[] | .out=>out

def cfg {K:ℕ} (q:Option (Phase K)) (v:Reg) (b:Bool) (p:ℕ)
    (rad digit:Fin K→ℕ) (data width out:List Bool):Cfg K:=
  ⟨q,v,owners b p rad digit data width out⟩

theorem address_to_launch {K:ℕ} (i:Fin K) (b:Bool) (p:ℕ) (rad digit:Fin K→ℕ) (data:List Bool):
    let newB:=LocalAddressChain.ownerFrom i b
    let key:=LocalAddressChain.resultFrom i p rad digit
    Ticks (TM2.step machine) (LocalAddressChain.priceFrom i p rad digit+1)
      (cfg (some (.address (.run i b .outer))) none b p rad digit data [] [])
      (cfg (some .launch) (some newB) newB key rad digit data [] []) := by
  dsimp only
  let newB:=LocalAddressChain.ownerFrom i b
  let key:=LocalAddressChain.resultFrom i p rad digit
  have hc:=address_prefix_run (LocalAddressChain.from_run i b p rad digit none) (by rfl)
  have hfinish:TM2.step addrMachine (LocalAddressChain.cfg (.done newB) none newB key rad digit)=
      some ⟨none,some newB,LocalAddressChain.owners newB key rad digit⟩:=rfl
  have hchild:=ticks_join hc (ticks_one hfinish)
  have hb:Related (addrLayout K) .address (fun _=>.launch)
      (LocalAddressChain.cfg (.run i b .outer) none b p rad digit)
      (cfg (some (.address (.run i b .outer))) none b p rad digit data [] []):=by
    refine ⟨rfl,rfl,?_⟩
    funext k; change (LocalAddressChain.owners b p rad digit k).map id=LocalAddressChain.owners b p rad digit k; simp
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (addrLayout K) .address (fun _=>.launch) addrMachine machine
      (fun _=>rfl) hchild hb
  have he:z=cfg (some .launch) (some newB) newB key rad digit data [] []:=by
    rcases z with ⟨q,r,s⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some .launch at hq
    change r=some newB at hr
    subst q;subst r
    congr 1
    funext k
    cases k with
    | addr k=>
      have hh:=congrFun hproj k
      simp [project,addrLayout] at hh
      exact hh
    | data=>exact hf .data (fun _=>by simp [addrLayout])
    | width=>exact hf .width (fun _=>by simp [addrLayout])
    | work=>exact hf .work (fun _=>by simp [addrLayout])
    | reversed=>exact hf .reversed (fun _=>by simp [addrLayout])
    | out=>exact hf .out (fun _=>by simp [addrLayout])
  exact he ▸ hz

theorem launch_step {K:ℕ} (b:Bool) (p:ℕ) (rad digit:Fin K→ℕ) (data:List Bool):
    TM2.step machine (cfg (some .launch) (some b) b p rad digit data [] [])=
      some (cfg (some (.read b .seek)) none b p rad digit data [false] []):=by
  cases b <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners]
  all_goals funext k;cases k <;> rfl

theorem read_run {K:ℕ} (b:Bool) (rad digit:Fin K→ℕ) (pre suf:List Bool) (x:Bool):
    Ticks (TM2.step machine) (2*pre.length+8)
      (cfg (some (.read b .seek)) none b pre.length rad digit (pre++[x]++suf) [false] [])
      (cfg (some .done) none b 0 rad digit (pre++[x]++suf) [] [x]) := by
  have hc:=RowLookup.lookup_run pre [x] suf
  simp only [List.length_singleton] at hc
  have hb:Related (lookupLayout K b) (.read b) (fun _=>.done)
      (RowLookup.cfg (some .seek) none (pre++[x]++suf) (RowLookup.tokens pre.length) (RowLookup.tokens 1) [] [] [])
      (cfg (some (.read b .seek)) none b pre.length rad digit (pre++[x]++suf) [false] []):=by
    refine ⟨rfl,rfl,?_⟩
    funext k;cases k <;> simp [project,lookupLayout,lookupSlot,cfg,owners,LocalAddressChain.owners,LocalAddressChain.tokens,LocalUnaryAddress.tokens,RowLookup.cfg,RowLookup.owners,RowLookup.tokens]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (lookupLayout K b) (.read b) (fun _=>.done)
      RowLookup.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some .done) none b 0 rad digit (pre++[x]++suf) [] [x]:=by
    rcases z with ⟨q,r,s⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some .done at hq
    change r=none at hr
    subst q;subst r
    congr 1
    funext k
    have hslots (c:RowLookup.Bank):s (lookupSlot b c)=RowLookup.owners (pre++[x]++suf) [] [] [] [] [x] c:=by
      have hh:=congrFun hproj c
      simp [lookupLayout,project] at hh
      simpa [RowLookup.cfg,List.append_assoc] using hh
    cases k with
    | data=>exact hslots .data
    | width=>exact hslots .width
    | work=>exact hslots .work
    | reversed=>exact hslots .reversed
    | out=>exact hslots .out
    | addr k=>
      cases k with
      | acc a=>
        by_cases ha:a=b
        · subst a;simpa [owners,LocalAddressChain.owners,LocalAddressChain.tokens,LocalUnaryAddress.tokens,lookupSlot,RowLookup.owners] using hslots .skip
        · have hh:=hf (.addr (.acc a)) (fun c=>by cases c <;> simp [lookupLayout,lookupSlot,ha])
          simpa [cfg,owners,LocalAddressChain.owners,ha] using hh
      | radix i=>exact hf _ (fun c=>by cases c <;> simp [lookupLayout,lookupSlot])
      | digit i=>exact hf _ (fun c=>by cases c <;> simp [lookupLayout,lookupSlot])
      | scratch=>exact hf _ (fun c=>by cases c <;> simp [lookupLayout,lookupSlot])
  rw [he] at hz
  convert hz using 1

theorem encoded_lookup {K:ℕ} (hK:0<K) (rad digit:Fin K→ℕ)
    (P:List ℕ→Bool) (h:LocalDense.Valid (List.ofFn rad) (List.ofFn digit)):
    let addr:=LocalDense.address (List.ofFn rad) (List.ofFn digit)
    let data:=LocalDense.table P (List.ofFn rad)
    let b:=LocalAddressChain.ownerFrom ⟨0,hK⟩ false
    Ticks (TM2.step machine) (LocalAddressChain.priceFrom ⟨0,hK⟩ 0 rad digit+2*addr+11)
      (cfg (some (.address (.run ⟨0,hK⟩ false .outer))) none false 0 rad digit data [] [])
      (cfg none none b 0 rad digit data [] [P (List.ofFn digit)]) := by
  dsimp only
  let i:Fin K:=⟨0,hK⟩
  let b:=LocalAddressChain.ownerFrom i false
  let addr:=LocalDense.address (List.ofFn rad) (List.ofFn digit)
  let data:=LocalDense.table P (List.ofFn rad)
  have h₁:=address_to_launch i false 0 rad digit data
  dsimp only at h₁
  rw [LocalAddressChain.from_zero_address] at h₁
  obtain ⟨pre,suf,hlen,hs⟩:=LocalDense.indexed_split data addr (P (List.ofFn digit))
    (LocalDense.table_at P _ _ h)
  have h₂:=ticks_one (launch_step b addr rad digit data)
  have h₃:=read_run b rad digit pre suf (P (List.ofFn digit))
  rw [hlen,←hs] at h₃
  have h₄:TM2.step machine (cfg (some .done) none b 0 rad digit data [] [P (List.ofFn digit)])=
      some (cfg none none b 0 rad digit data [] [P (List.ofFn digit)]):=rfl
  have ht:=ticks_join (ticks_join (ticks_join h₁ h₂) h₃) (ticks_one h₄)
  convert ht using 1 ; dsimp [i,addr] ; omega

end SharpSparseBases.Algorithm.Binary.LocalAddressLookup
