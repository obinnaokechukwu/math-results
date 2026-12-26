module
public import SharpSparseBases.AlgorithmMachineOdometerSerial
public import SharpSparseBases.AlgorithmOdometerFlags
public import SharpSparseBases.AlgorithmOdometerWidth
public import SharpSparseBases.AlgorithmMachineCompactBounds

/-! Physical flag-driven key enumeration. The serial key evaluator consumes
the current unary state; the odometer increments it in place. All output
records are physically accumulated in reverse, then reversed once on overflow. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.OdometerLoop
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler StackLinker
open Odometer

inductive Bank | serial (k : OdometerSerial.Bank) | work | final deriving DecidableEq, Repr, Fintype
inductive Phase | serial (p : OdometerSerial.Phase) | advance (p : Odometer.Phase) | again | finish | done
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg

def serialLayout : Layout OdometerSerial.Alphabet Alphabet :=
  ⟨⟨Bank.serial,fun _ _ h=>Bank.serial.inj h⟩,fun _=>Equiv.refl Bool⟩
def counterSlot : Odometer.Bank→Bank | .source=>.serial .source | .work=>.work
def counterLayout : Layout Odometer.Alphabet Alphabet :=
  ⟨⟨counterSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def counterFinish (r : Reg) : Phase := if r=some true then .again else .finish

def machine : Phase→Stmt
  | .serial p=>relocate serialLayout Phase.serial (fun _=>.advance .next) (OdometerSerial.machine p)
  | .advance p=>relocate counterLayout Phase.advance counterFinish (Odometer.machine p)
  | .again=>.load (fun _=>none) (.goto fun _=>.serial .init)
  | .finish=>.pop (.serial .keys) (fun _ x=>x) (.branch Option.isSome
      (.push .final (fun r=>r.getD false) (.goto fun _=>.finish)) (.goto fun _=>.done))
  | .done=>.halt

def owners (b : ℕ) (source keys out : List Bool) : Bank→List Bool
  | .serial k=>OdometerSerial.owners source [] [] (bits b 0) [] [] keys k
  | .work=>[] | .final=>out

def start (b : ℕ) (ds : List Digit) (keys out : List Bool) : Cfg :=
  ⟨some (.serial .init),none,owners b (wire ds) keys out⟩

def finishState (b : ℕ) (ds : List Digit) (keys out : List Bool) : Cfg :=
  ⟨some .finish,some false,owners b (wire ds) keys out⟩

def halted (b : ℕ) (ds : List Digit) (out : List Bool) : Cfg :=
  ⟨none,none,owners b (wire ds) [] out⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by
  cases p with
  | serial p=>rw [machine,relocate_calls];exact OdometerSerial.stack_calls p
  | advance p=>rw [machine,relocate_calls];exact Odometer.stack_calls p
  | again | finish | done=>decide

private theorem serialGet {s : Bank→List Bool} {t : OdometerSerial.Bank→List Bool}
    (h : project serialLayout s=t) (k : OdometerSerial.Bank) : s (.serial k)=t k := by
  have hh:=congrFun h k;change (s (.serial k)).map id=t k at hh;simpa using hh
private theorem counterGet {s : Bank→List Bool} {t : Odometer.Bank→List Bool}
    (h : project counterLayout s=t) (k : Odometer.Bank) : s (counterSlot k)=t k := by
  have hh:=congrFun h k;change (s (counterSlot k)).map id=t k at hh;simpa using hh

private theorem digitWire_eq (ds : List Digit) : OdometerSerial.digitWire ds=wire ds := rfl
private theorem currentDegree_eq (ds : List Digit) : OdometerSerial.currentDegree ds=currentDegree ds := rfl

theorem one_key (b : ℕ) (ds : List Digit) (keys out : List Bool)
    (hfit : ∀ d∈ds,d.2<2^b) :
    ∃ n≤OdometerSerial.serialPrice b ds+2*(wire ds).length+4,
      let next:=nextDigits ds
      let newKeys:=(CompactRow.keyWire b (currentDegree ds)).reverse++keys
      Ticks (TM2.step machine) n (start b ds keys out)
        (if next.1 then start b next.2 newKeys out else finishState b next.2 newKeys out) := by
  let newKeys:=(CompactRow.keyWire b (currentDegree ds)).reverse++keys
  have hser:=OdometerSerial.encoded_key b ds keys hfit
  have hrel : Related serialLayout Phase.serial (fun _=>.advance .next)
      (OdometerSerial.input b ds keys) (start b ds keys out) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change ((owners b (wire ds) keys out) (.serial k)).map id=_
    rw [List.map_id]
    rfl
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next serialLayout Phase.serial (fun _=>.advance .next)
    OdometerSerial.machine machine (fun _=>rfl) hser hrel
  have heq : s=owners b (wire ds) newKeys out := by
    funext k
    cases k with
    | serial j=>exact serialGet hsv j
    | work | final=>apply hsf;intro j;cases j <;> decide +revert
  subst s
  obtain ⟨n,hn,hstep⟩:=encoded_step ds
  have hr : Related counterLayout Phase.advance counterFinish (Odometer.input ds)
      ⟨some (.advance .next),none,owners b (wire ds) newKeys out⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change ((owners b (wire ds) newKeys out) (counterSlot k)).map id=_
    rw [List.map_id];cases k <;> rfl
  obtain ⟨t,ht,htv,htf⟩:=halt_to_next counterLayout Phase.advance counterFinish
    Odometer.machine machine (fun _=>rfl) hstep hr
  have heq' : t=owners b (wire (nextDigits ds).2) newKeys out := by
    funext k
    cases k with
    | work=>exact counterGet htv .work
    | final=>apply htf;intro j;cases j <;> decide
    | serial j=>cases j with
      | source=>exact counterGet htv .source
      | saved | used | template | copyWork | word | incWork | degree | coordWork | recordWork | keys=>
        apply htf;intro k;cases k <;> decide
  subst t
  have hh:=ticks_join hs ht
  cases hf : (nextDigits ds).1 with
  | false=>
    refine ⟨OdometerSerial.serialPrice b ds+n,by omega,?_⟩
    simpa [counterFinish,Odometer.output,hf,finishState,newKeys] using hh
  | true=>
    have ha : TM2.step machine ⟨some .again,some true,owners b (wire (nextDigits ds).2) newKeys out⟩=
      some (start b (nextDigits ds).2 newKeys out):=rfl
    have hh' : Ticks (TM2.step machine) (OdometerSerial.serialPrice b ds+n) (start b ds keys out)
      ⟨some .again,some true,owners b (wire (nextDigits ds).2) newKeys out⟩:=by
      simpa [counterFinish,Odometer.output,hf] using hh
    refine ⟨OdometerSerial.serialPrice b ds+n+1,by omega,?_⟩
    simpa [hf,newKeys] using ticks_join hh' (ticks_one ha)

set_option linter.unusedSimpArgs false in
private theorem reverseStep (b : ℕ) (ds : List Digit) (x : Bool) (keys out : List Bool) (r : Reg) :
    TM2.step machine ⟨some .finish,r,owners b (wire ds) (x::keys) out⟩=
      some ⟨some .finish,some x,owners b (wire ds) keys (x::out)⟩ := by
  simp [TM2.step,TM2.stepAux,machine,owners,OdometerSerial.owners,Function.update]
  funext k;cases k <;> first | rfl | (rename_i j;cases j <;> rfl)

theorem reverseKeys (b : ℕ) (ds : List Digit) (keys out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (keys.length+2) ⟨some .finish,r,owners b (wire ds) keys out⟩
      (halted b ds (keys.reverse++out)) := by
  induction keys generalizing out r with
  | nil=>
    have h : TM2.step machine ⟨some .finish,r,owners b (wire ds) [] out⟩=
        some ⟨some .done,none,owners b (wire ds) [] out⟩ := by
      simp [TM2.step,TM2.stepAux,machine,owners,OdometerSerial.owners]
    have h' : TM2.step machine ⟨some .done,none,owners b (wire ds) [] out⟩=some (halted b ds out):=rfl
    exact .cons h (.cons h' (.nil _))
  | cons x xs ih=>
    have ht:=Ticks.cons (reverseStep b ds x xs out r) (ih (x::out) (some x))
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

def keyBlock (b : ℕ) (ds : List Digit) : List Bool := CompactRow.keyWire b (currentDegree ds)

theorem run_cycle (b m S W K : ℕ) (ds : List Digit) (keys out : List Bool)
    (hflags : flags (m+1) ds=List.replicate m true++[false])
    (hbudget : ∀ t∈trace (m+1) ds,
      OdometerSerial.serialPrice b t≤S ∧ (wire t).length≤W ∧ (keyBlock b t).length≤K ∧ ∀ d∈t,d.2<2^b) :
    ∃ n≤(m+1)*(S+2*W+4+K)+keys.length+2,
      Ticks (TM2.step machine) n (start b ds keys out)
        (halted b (advance (m+1) ds) (keys.reverse++(trace (m+1) ds).flatMap (keyBlock b)++out)) := by
  induction m generalizing ds keys with
  | zero=>
    have hf : (nextDigits ds).1=false := by simpa [flags] using hflags
    obtain ⟨hS,hW,hK,hfit⟩:=hbudget ds (by simp [trace])
    obtain ⟨n,hn,ht⟩:=one_key b ds keys out hfit
    let newKeys:=(keyBlock b ds).reverse++keys
    have ht' : Ticks (TM2.step machine) n (start b ds keys out) (finishState b (nextDigits ds).2 newKeys out) := by
      simpa [hf,newKeys,keyBlock] using ht
    have hrev:=reverseKeys b (nextDigits ds).2 newKeys out (some false)
    have hf' := ticks_join ht' hrev
    refine ⟨n+(newKeys.length+2),?_,?_⟩
    · simp [newKeys]
      omega
    · simpa [finishState,newKeys,advance,trace,List.reverse_append,List.reverse_reverse,List.append_assoc] using hf'
  | succ m ih=>
    have hf : (nextDigits ds).1=true := by simpa [flags,List.replicate_succ] using congrArg List.head? hflags
    have hrest : flags (m+1) (nextDigits ds).2=List.replicate m true++[false] := by
      simpa only [flags,List.replicate_succ,List.cons_append,List.cons.injEq,true_and,hf] using hflags
    obtain ⟨hS,hW,hK,hfit⟩:=hbudget ds (by simp [trace])
    obtain ⟨n,hn,ht⟩:=one_key b ds keys out hfit
    let newKeys:=(keyBlock b ds).reverse++keys
    have ht' : Ticks (TM2.step machine) n (start b ds keys out) (start b (nextDigits ds).2 newKeys out) := by
      simpa [hf,newKeys,keyBlock] using ht
    obtain ⟨t,htb,hT⟩:=ih (nextDigits ds).2 newKeys hrest
      (fun t h=>hbudget t (by rw [trace,List.mem_cons];exact Or.inr h))
    refine ⟨n+t,?_ ,?_⟩
    · simp only [newKeys,List.length_append,List.length_reverse] at htb
      rw [Nat.add_mul]
      omega
    · simpa [newKeys,advance,trace,List.reverse_append,List.reverse_reverse,List.flatMap_cons,List.append_assoc] using ticks_join ht' hT

theorem keys_trace_source (b : ℕ) (caps : Degree) :
    (trace (degrees caps).length (initialDigits caps)).flatMap (keyBlock b)++[false]=CompactRow.keysWire b (degrees caps) := by
  unfold keyBlock CompactRow.keysWire
  rw [←List.flatMap_map currentDegree (CompactRow.keyWire b),trace_source_order]

def stateWidth (caps : Degree) : ℕ := caps.sum+3*caps.length+1
def serialBound (b : ℕ) (caps : Degree) : ℕ := 100*(b+1)*stateWidth caps+20
def enumPrice (b : ℕ) (caps : Degree) : ℕ :=
  (degrees caps).length*(serialBound b caps+2*stateWidth caps+4+CompactBounds.keyLen b caps.length)+2

def input (b : ℕ) (caps : Degree) : Cfg := start b (initialDigits caps) [] [false]
def output (b : ℕ) (caps : Degree) : Cfg :=
  halted b (initialDigits caps) (CompactRow.keysWire b (degrees caps))

theorem encoded_keys (b : ℕ) (caps : Degree) (hc : ∀ c∈caps,c<2^b) :
    ∃ n≤enumPrice b caps,Ticks (TM2.step machine) n (input b caps) (output b caps) := by
  have hp:=degrees_length_pos caps
  let m:=(degrees caps).length-1
  have hm : m+1=(degrees caps).length := by dsimp [m];omega
  have hflags : flags (m+1) (initialDigits caps)=List.replicate m true++[false] := by
    rw [hm,flags_source_cycle]
  have hbudget (t : List Digit) (ht : t∈trace (m+1) (initialDigits caps)) :
      OdometerSerial.serialPrice b t≤serialBound b caps ∧ (wire t).length≤stateWidth caps ∧
      (keyBlock b t).length≤CompactBounds.keyLen b caps.length ∧ ∀ d∈t,d.2<2^b := by
    have htcap := (trace_caps _ _ t ht).trans (initialDigits_caps caps)
    have hlen:=congrArg List.length htcap
    rw [caps_length,List.length_reverse] at hlen
    have hW : (wire t).length=stateWidth caps := by unfold stateWidth;rw [wire_length,htcap,hlen,List.sum_reverse]
    refine ⟨?_,hW.le,?_,?_⟩
    · have h := OdometerSerial.serialPrice_bound b t
      rw [digitWire_eq,hW] at h
      exact h
    · unfold keyBlock
      rw [CompactBounds.key_length]
      apply CompactBounds.keyLen_mono
      simp [currentDegree,hlen]
    · intro d hd
      have hmem : d.1+d.2∈capacities t:=List.mem_map.mpr ⟨d,hd,rfl⟩
      rw [htcap,List.mem_reverse] at hmem
      exact (by omega : d.2≤d.1+d.2).trans_lt (hc _ hmem)
  obtain ⟨n,hn,ht⟩:=run_cycle b m (serialBound b caps) (stateWidth caps) (CompactBounds.keyLen b caps.length)
    (initialDigits caps) [] [false] hflags hbudget
  rw [hm,advance_full_cycle] at ht
  refine ⟨n,?_ ,?_⟩
  · simpa [enumPrice,hm] using hn
  · simpa [input,output,keys_trace_source] using ht

end SharpSparseBases.Algorithm.Binary.OdometerLoop
