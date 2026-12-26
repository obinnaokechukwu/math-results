module
public import SharpSparseBases.AlgorithmMachineGridSiteLoop
public import SharpSparseBases.AlgorithmMachineGridSiteOrder
public import SharpSparseBases.AlgorithmMachineLocalAddressLookup

/-! Actual full x,y,c-to-x,c,y marked table permutation. The
physical odometer varies y first, c second, x last, preserving
the original dense cell-mark array. No provided permutation
oracle: the fixed coordinate permutation is finite control. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridGlobalTranspose
open Turing ConditionalTM2 CountedStackCompiler StackLinker LocalOdometer
inductive Bank | read (k:LocalAddressLookup.Bank 3) | hi (j:Fin 3) | rev | out
deriving DecidableEq, Repr, Fintype
inductive Phase | read (p:LocalAddressLookup.Phase 3) | emit | advance (p:LocalOdometer.Phase 3) | after (wrap:Bool) | reverse | done
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def readLayout :Layout (LocalAddressLookup.Alphabet (K:=3)) Alphabet:=⟨⟨Bank.read,fun _ _ h=>Bank.read.inj h⟩,fun _=>Equiv.refl Bool⟩
def slotAxis : Fin 3→Fin 3:=![1,2,0]
def invAxis : Fin 3→Fin 3:=![2,0,1]
theorem inv_slot (i:Fin 3):invAxis (slotAxis i)=i:=by fin_cases i <;> rfl
theorem slot_inv (i:Fin 3):slotAxis (invAxis i)=i:=by fin_cases i <;> rfl
theorem slot_inj : Function.Injective slotAxis:=Function.LeftInverse.injective inv_slot
def odRad (r:Fin 3→ℕ):Fin 3→ℕ:=fun i=>r (slotAxis i)
def odSlot :LocalOdometer.Bank 3→Bank | .lo j=>.read (.addr (.digit (slotAxis j))) | .hi j=>.hi j
def odLayout :Layout (LocalOdometer.Alphabet (K:=3)) Alphabet:=⟨⟨odSlot,by intro k l h;cases k <;> cases l <;> simp_all [odSlot];exact slot_inj h⟩,fun _=>Equiv.refl Bool⟩
def start:Phase:=.read (.address (.run 0 false .outer))
def pop (k:Bank) (q:Stmt):Stmt:=.pop k (fun _ x=>x) q
def put (k:Bank) (q:Stmt):Stmt:=.push k (fun r=>r.getD false) q
def go (p:Phase):Stmt:=.goto fun _=>p
def machine :Phase→Stmt
 | .read p=>relocate readLayout Phase.read (fun _=>.emit) (LocalAddressLookup.machine p)
 | .emit=>pop (.read .out) (put .rev (.load (fun _=>none) (go (.advance (firstPhase 3)))))
 | .advance p=>relocate odLayout Phase.advance (fun r=>.after (r.getD true)) (LocalOdometer.machine p)
 | .after true=>.load (fun _=>none) (go .reverse)
 | .after false=>.load (fun _=>none) (go start)
 | .reverse=>pop .rev (.branch Option.isSome (put .out (go .reverse)) (go .done))
 | .done=>.halt

def rad (R N C:ℕ):Fin 3→ℕ:=![R,N,C]
def digits (s:State 3):Fin 3→ℕ:=fun i=>(s.1 (invAxis i)).length
def owners (s:State 3) (r:Fin 3→ℕ) (data rev out bit:List Bool):Bank→List Bool
 | .read k=>LocalAddressLookup.owners false 0 r (digits s) data [] bit k
 | .hi j=>s.2 j | .rev=>rev | .out=>out
def cfg (p:Phase) (v:Reg) (s:State 3) (r:Fin 3→ℕ) (data rev out bit:List Bool):Cfg:=⟨some p,v,owners s r data rev out bit⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | read p=>rw [machine,relocate_calls];exact LocalAddressLookup.stack_calls p
  | advance p=>rw [machine,relocate_calls];exact (LocalOdometer.stack_calls p).trans (by decide)
  | after b=>cases b <;> decide
  | emit | reverse | done=>decide

def bitAt (r:Fin 3→ℕ) (P:List ℕ→Bool) (n:ℕ):Bool:=P (List.ofFn (digits (iterate (initialState (odRad r)) n)))
def stepPrice (r:Fin 3→ℕ) (U n:ℕ):ℕ:=
  let s:=iterate (initialState (odRad r)) n
  LocalAddressChain.priceFrom (0:Fin 3) 0 r (digits s)+2*LocalDense.address (List.ofFn r) (List.ofFn (digits s))+11+3*(U+2)+3
set_option linter.unusedSimpArgs false in
theorem encoded_stage (r:Fin 3→ℕ) (hr:∀i,0<r i) (U n:ℕ) (hU:∀i,r i≤U) (P:List ℕ→Bool) (rev:List Bool):
    let s:=iterate (initialState (odRad r)) n
    let z:=iterate (initialState (odRad r)) (n+1)
    let data:=LocalDense.table P (List.ofFn r)
    ∃ t≤stepPrice r U n,Ticks (TM2.step machine) t (cfg start none s r data rev [] [])
      (cfg (if overflow s then .reverse else start) none z r data (bitAt r P n::rev) [] []) := by
  intro s z data
  have hv:∀i,digits s i<r i:=by
    intro i
    have h:=iterate_radix (initialState (odRad r)) n (invAxis i)
    rw [initial_radix (odRad r) (fun j=>hr (slotAxis j))] at h;unfold radix at h
    simp only [odRad,slot_inv] at h
    change (s.1 (invAxis i)).length+(s.2 (invAxis i)).length+1=r i at h
    unfold digits;omega
  have hvalid:=LocalGridMembership.valid_ofFn r (fun i=>⟨digits s i,hv i⟩)
  have hd:=LocalAddressLookup.encoded_lookup (K:=3) (by decide) r (digits s) P hvalid
  have hr0:Related readLayout Phase.read (fun _=>.emit)
      (LocalAddressLookup.cfg (some (.address (.run 0 false .outer))) none false 0 r (digits s) data [] []) (cfg start none s r data rev [] []) := by
    refine ⟨rfl,rfl,?_⟩;funext k;change (LocalAddressLookup.owners false 0 r (digits s) data [] [] k).map id=_;rw [List.map_id];rfl
  obtain ⟨a,h0,hV,hF⟩:=halt_to_next readLayout Phase.read (fun _=>.emit) LocalAddressLookup.machine machine (fun _=>rfl) hd hr0
  let v:=bitAt r P n
  let q:=LocalAddressChain.ownerFrom (0:Fin 3) false
  have hg (k:LocalAddressLookup.Bank 3):a (.read k)=LocalAddressLookup.owners q 0 r (digits s) data [] [v] k:=by
    have h:=congrFun hV k;change (a (.read k)).map id=_ at h;rw [List.map_id] at h;exact h
  have he:a=owners s r data rev [] [v]:=by
    funext k;cases k with
    | read k=>cases k with
      | addr k=>cases k with
        | acc b=>simpa [owners,LocalAddressLookup.owners,LocalAddressChain.owners,LocalAddressChain.tokens,LocalUnaryAddress.tokens] using hg (.addr (.acc b))
        | _=>exact hg _
      | _=>exact hg _
    | hi j | rev | out=>apply hF;intro k;cases k <;> simp [readLayout]
  subst a
  have h1:TM2.step machine (cfg .emit none s r data rev [] [v])=some (cfg (.advance (firstPhase 3)) none s r data (v::rev) [] []):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,LocalAddressLookup.owners,Function.update]
    funext k;cases k with | read k=>cases k <;> rfl | _=>rfl
  have hcan:=iterate_canonical (odRad r) n
  have hcan':=iterate_canonical (odRad r) (n+1)
  obtain ⟨t,ht,ho⟩:=actual_iterate_step (odRad r) (fun j=>hr (slotAxis j)) U n (fun j=>hU (slotAxis j)) none
  have hrO:Related odLayout Phase.advance (fun u=>.after (u.getD true)) (LocalOdometer.cfg (firstPhase 3) none s.1 s.2)
      (cfg (.advance (firstPhase 3)) none s r data (v::rev) [] []) := by
    refine ⟨rfl,rfl,?_⟩;funext k
    cases k with
    | lo j=>simp [project,odLayout,odSlot,cfg,owners,LocalAddressLookup.owners,LocalAddressChain.owners,LocalAddressChain.tokens,LocalUnaryAddress.tokens,digits,LocalOdometer.cfg,LocalOdometer.owners,inv_slot];exact (hcan j).1.symm
    | hi j=>simp [project,odLayout,odSlot,cfg,owners,LocalOdometer.cfg,LocalOdometer.owners]
  obtain ⟨b,h2,hv2,hf2⟩:=halt_to_next odLayout Phase.advance (fun u=>.after (u.getD true)) LocalOdometer.machine machine (fun _=>rfl) ho hrO
  have hget (k:LocalOdometer.Bank 3):b (odSlot k)=LocalOdometer.owners z.1 z.2 k:=by
    have h:=congrFun hv2 k;change (b (odSlot k)).map id=_ at h;rw [List.map_id] at h;exact h
  have hB:b=owners z r data (v::rev) [] []:=by
    funext k;cases k with
    | hi j=>exact hget (.hi j)
    | read k=>cases k with
      | addr k=>cases k with
        | digit j=>
          have h:=hget (.lo (invAxis j))
          change b (.read (.addr (.digit (slotAxis (invAxis j)))))=z.1 (invAxis j) at h
          rw [slot_inv,(hcan' (invAxis j)).1] at h;exact h
        | acc _ | radix _ | scratch=>apply hf2;intro j;cases j <;> simp [odLayout,odSlot]
      | _=>apply hf2;intro j;cases j <;> simp [odLayout,odSlot]
    | rev | out=>apply hf2;intro j;cases j <;> simp [odLayout,odSlot]
  subst b
  have h3:TM2.step machine (cfg (.after (overflow s)) (some (overflow s)) z r data (v::rev) [] [])=some (cfg (if overflow s then .reverse else start) none z r data (v::rev) [] []):=by cases h:overflow s <;> rfl
  refine ⟨LocalAddressChain.priceFrom (0:Fin 3) 0 r (digits s)+2*LocalDense.address (List.ofFn r) (List.ofFn (digits s))+11+1+t+1,?_,?_⟩
  · change _≤LocalAddressChain.priceFrom (0:Fin 3) 0 r (digits s)+2*LocalDense.address (List.ofFn r) (List.ofFn (digits s))+11+3*(U+2)+3;omega
  · exact ticks_join (ticks_join (ticks_join h0 (ticks_one h1)) h2) (ticks_one h3)

def outputBits (r:Fin 3→ℕ) (P:List ℕ→Bool) (n:ℕ):ℕ→List Bool
 | 0=>[] | k+1=>bitAt r P n::outputBits r P (n+1) k
def runPrice (r:Fin 3→ℕ) (U n:ℕ):ℕ→ℕ
 | 0=>0 | k+1=>stepPrice r U n+runPrice r U (n+1) k

theorem encoded_until_end (r:Fin 3→ℕ) (hr:∀i,0<r i) (U n:ℕ) (hU:∀i,r i≤U) (P:List ℕ→Bool) (rev:List Bool)
    (hn:n<capacity (initialState (odRad r))):
    let cap:=capacity (initialState (odRad r))
    let data:=LocalDense.table P (List.ofFn r)
    ∃ t≤runPrice r U n (cap-n),Ticks (TM2.step machine) t (cfg start none (iterate (initialState (odRad r)) n) r data rev [] [])
      (cfg .reverse none (iterate (initialState (odRad r)) cap) r data ((outputBits r P n (cap-n)).reverse++rev) [] []) := by
  intro cap data
  obtain ⟨t,ht,h⟩:=encoded_stage r hr U n hU P rev
  have hov:=iterate_overflow (odRad r) n hn
  change overflow (iterate (initialState (odRad r)) n)=decide (n+1=cap) at hov
  rw [hov] at h
  by_cases hlast:n+1=cap
  · have hc:cap-n=1:=by omega
    rw [hc]
    simp [outputBits,runPrice,hlast] at h ⊢
    exact ⟨t,ht,h⟩
  · have hn':n+1<cap:=by omega
    have hc:cap-n=(cap-(n+1))+1:=by omega
    rw [hc]
    simp [hlast] at h
    obtain ⟨u,hu,h'⟩:=encoded_until_end r hr U (n+1) hU P (bitAt r P n::rev) hn'
    refine ⟨t+u,?_,?_⟩
    · change u≤runPrice r U (n+1) (cap-(n+1)) at hu
      simp [runPrice];omega
    · simpa [outputBits,List.reverse_cons,List.append_assoc,data,cap] using ticks_join h h'
termination_by capacity (initialState (odRad r))-n
decreasing_by omega

set_option linter.unusedSimpArgs false in
theorem reverse_run (s:State 3) (r:Fin 3→ℕ) (data rev out:List Bool) (v:Reg):
    Ticks (TM2.step machine) (rev.length+2) (cfg .reverse v s r data rev out [])
      ⟨none,none,owners s r data [] (rev.reverse++out) []⟩ := by
  induction rev generalizing out v with
  | nil=>
    have h:TM2.step machine (cfg .reverse v s r data [] out [])=some (cfg .done none s r data [] out []):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,go]
    exact .cons h (.cons rfl (.nil _))
  | cons x xs ih=>
    have h:TM2.step machine (cfg .reverse v s r data (x::xs) out [])=some (cfg .reverse (some x) s r data xs (x::out) []):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,Function.update];funext k;cases k <;> rfl
    simpa [List.reverse_cons,List.append_assoc] using Ticks.cons h (ih (x::out) (some x))

theorem encoded (r:Fin 3→ℕ) (hr:∀i,0<r i) (U:ℕ) (hU:∀i,r i≤U) (P:List ℕ→Bool):
    let cap:=capacity (initialState (odRad r))
    let data:=LocalDense.table P (List.ofFn r)
    let out:=outputBits r P 0 cap
    ∃ t≤runPrice r U 0 cap+out.length+2,Ticks (TM2.step machine) t (cfg start none (initialState (odRad r)) r data [] [] [])
      ⟨none,none,owners (iterate (initialState (odRad r)) cap) r data [] out []⟩ := by
  intro cap data out
  have hc:0<cap:=by have h:=rank_lt_capacity (initialState (odRad r));rw [initial_rank] at h;exact h
  obtain ⟨t,ht,h⟩:=encoded_until_end r hr U 0 hU P [] hc
  simp only [Nat.sub_zero,List.append_nil,iterate] at h ht
  have h' :=reverse_run (iterate (initialState (odRad r)) cap) r data out.reverse [] none
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at h'
  change t≤runPrice r U 0 cap at ht
  exact ⟨t+(out.length+2),by omega,ticks_join h h'⟩
end SharpSparseBases.Algorithm.Binary.GridGlobalTranspose
