module
public import SharpSparseBases.AlgorithmMachineBestScan
public import SharpSparseBases.AlgorithmMachineProductTape
import all SharpSparseBases.AlgorithmMachineBestScan
import Mathlib.Tactic

/-! Actual repeated best scan over a variable-length raw serial record
stream. The computation selects and keeps the current minimum ratio,
not a supplied sequence of comparisons. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.BestScan
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

def pick (a b:Record):Record :=
  if a.num*b.den≤b.num*a.den then a else b

def oneStepClock (w M:ℕ):ℕ:=40*w^2+90*w+100+16*M

theorem oneStep (w M:ℕ) (a b:Record) (tail:List Bool) (r:Register)
    (ha:a.num<2^w) (hb:a.den<2^w) (hc:b.num<2^w) (hd:b.den<2^w)
    (had:a.num*b.den<2^w) (hcb:b.num*a.den<2^w)
    (hpa:a.payload.length≤M) (hpb:b.payload.length≤M) :
    ∃ n≤oneStepClock w M,Ticks (TM2.step machine) n
      (state (some (.next true)) r (clean (true::(BestLoad.wire w b++tail)) (BestLoad.word w a) (fun _=>[])))
      (state (some (.next true)) none (clean tail (BestLoad.word w (pick a b)) (fun _=>[]))) := by
  let keep:=decide (a.num*b.den≤b.num*a.den)
  let old:=BestLoad.word w a
  let fresh:=BestLoad.word w b
  let o1:=Function.update old BestLoad.Field.num (if keep then old .num else fresh .num)
  let f1:=Function.update fresh BestLoad.Field.num []
  let o2:=Function.update o1 BestLoad.Field.den (if keep then o1 .den else f1 .den)
  let f2:=Function.update f1 BestLoad.Field.den []
  let o3:=Function.update o2 BestLoad.Field.payload (if keep then o2 .payload else f2 .payload)
  let f3:=Function.update f2 BestLoad.Field.payload []
  have hl:=load_fresh w a b tail r
  obtain ⟨n,hn,hr⟩:=ratio_stage w a b tail ha hb hc hd had hcb
  have hclean:=cleanup w a b tail
  obtain ⟨m1,hm1,h1⟩:=choose_field .num keep tail old fresh
  obtain ⟨m2,hm2,h2⟩:=choose_field .den keep tail o1 f1
  obtain ⟨m3,hm3,h3⟩:=choose_field .payload keep tail o2 f2
  change Ticks (TM2.step machine) m1 _ (state (some (.flag .den keep)) none (clean tail o1 f1)) at h1
  change Ticks (TM2.step machine) m2 _ (state (some (.flag .payload keep)) none (clean tail o2 f2)) at h2
  have hall:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join hl hr) hclean) h1) h2) h3
  change Ticks (TM2.step machine) _ _ (state (some (.next true)) none (clean tail o3 f3)) at hall
  have he1:o3=BestLoad.word w (pick a b) := by
    funext f
    by_cases h:a.num*b.den≤b.num*a.den
    · cases f <;> simp [o3,o2,o1,f2,f1,old,fresh,keep,pick,h]
    · cases f <;> simp [o3,o2,o1,f2,f1,old,fresh,keep,pick,h]
  have he2:f3=(fun _=>[]) := by funext f;cases f <;> rfl
  rw [he1,he2] at hall
  refine ⟨_,?_,hall⟩
  have ho1:o1 BestLoad.Field.den=bits w a.den := rfl
  have hf1:f1 BestLoad.Field.den=bits w b.den := rfl
  have ho2:o2 BestLoad.Field.payload=a.payload := rfl
  have hf2:f2 BestLoad.Field.payload=b.payload := rfl
  rw [ho1,hf1,bits_length,bits_length] at hm2
  rw [ho2,hf2] at hm3
  simp [old,fresh,BestLoad.word,bits_length] at hm1
  unfold oneStepClock
  omega

def Good (u M:ℕ) (a:Record):Prop :=
  a.num<2^u ∧ 0<a.den ∧ a.den<2^u ∧ a.payload.length≤M

theorem Good.pick {u M:ℕ} {a b:Record} (ha:Good u M a) (hb:Good u M b) : Good u M (pick a b) := by
  unfold BestScan.pick
  split <;> assumption

theorem oneStep_good (u M:ℕ) (a b:Record) (tail:List Bool) (r:Register)
    (ha:Good u M a) (hb:Good u M b) :
    let w:=2*u+1
    ∃ n≤oneStepClock w M,Ticks (TM2.step machine) n
      (state (some (.next true)) r (clean (true::(BestLoad.wire w b++tail)) (BestLoad.word w a) (fun _=>[])))
      (state (some (.next true)) none (clean tail (BestLoad.word w (pick a b)) (fun _=>[]))) := by
  intro w
  have hw:2^u≤2^w:=Nat.pow_le_pow_right (by decide) (by unfold w;omega)
  have hp1:a.num*b.den≤2^u*2^u:=Nat.mul_le_mul ha.1.le hb.2.2.1.le
  have hp2:b.num*a.den≤2^u*2^u:=Nat.mul_le_mul hb.1.le ha.2.2.1.le
  have hpow:2^u*2^u<2^w:=by
    unfold w
    rw [←pow_add,show u+u=2*u by omega,pow_succ]
    have hh:0<2^(2*u):=by positivity
    omega
  exact oneStep w M a b tail r (ha.1.trans_le hw) (ha.2.2.1.trans_le hw)
    (hb.1.trans_le hw) (hb.2.2.1.trans_le hw) (hp1.trans_lt hpow) (hp2.trans_lt hpow) ha.2.2.2 hb.2.2.2

def recordsWire (w:ℕ) : List Record→List Bool
  | []=>[false]
  | b::bs=>true::BestLoad.wire w b++recordsWire w bs

theorem foldScan (u M:ℕ) (a:Record) (bs:List Record) (r:Register) (ha:Good u M a)
    (hbs:∀b∈bs,Good u M b) :
    let w:=2*u+1
    ∃ n≤bs.length*oneStepClock w M,∃ z,
      Ticks (TM2.step machine) n
        (state (some (.next true)) r (clean (recordsWire w bs) (BestLoad.word w a) (fun _=>[])))
        (state (some (.next true)) z (clean [false] (BestLoad.word w (bs.foldl pick a)) (fun _=>[]))) := by
  intro w
  induction bs generalizing a r with
  | nil=>exact ⟨0,by simp,r,.nil _⟩
  | cons b bs ih=>
    have hb:=hbs b (by simp)

    obtain ⟨n,hn,h1⟩:=oneStep_good u M a b (recordsWire w bs) r ha hb
    obtain ⟨m,hm,z,h2⟩:=ih (pick a b) none (ha.pick hb) (fun c hc=>hbs c (by simp [hc]))
    change n≤oneStepClock w M at hn
    refine ⟨n+m,?_,z,?_⟩
    · simp only [List.length_cons,Nat.add_mul,one_mul]
      omega
    · exact ticks_join h1 h2

def scanWire (u:ℕ) (a:Record) (bs:List Record):List Bool :=
  recordsWire (2*u+1) (a::bs)

def scanClock (u M count:ℕ):ℕ:=
  8*(2*u+1)+4*M+16+count*oneStepClock (2*u+1) M

def input (raw:List Bool):Cfg:=state (some (.next false)) none (clean raw (fun _=>[]) (fun _=>[]))

theorem encoded_scan (u M:ℕ) (a:Record) (bs:List Record) (ha:Good u M a) (hbs:∀b∈bs,Good u M b) :
    ∃ n≤scanClock u M bs.length,Ticks (TM2.step machine) n (input (scanWire u a bs))
      (state none (some false) (clean [] (BestLoad.word (2*u+1) (bs.foldl pick a)) (fun _=>[]))) := by
  let w:=2*u+1
  have h1:=load_old w a (recordsWire w bs) none
  obtain ⟨n,hn,z,h2⟩:=foldScan u M a bs none ha hbs
  have h3:=ticks_one (nextEnd (BestLoad.word w (bs.foldl pick a)) (fun _=>[]) z)
  have h4:=ticks_one (haltStep (BestLoad.word w (bs.foldl pick a)) (fun _=>[]))
  have ht:=ticks_join (ticks_join (ticks_join h1 h2) h3) h4
  refine ⟨_,?_,ht⟩
  unfold scanClock
  change n≤bs.length*oneStepClock w M at hn
  have hh:=ha.2.2.2
  change 8*w+4*a.payload.length+14+n+1+1≤8*w+4*M+16+bs.length*oneStepClock w M
  omega

def tapeInput (raw:List Bool):TapeCfg Alphabet Phase Register :=TM1.init (trInit Bank.stream raw)

theorem input_related (raw:List Bool):TrCfg (input raw) (tapeInput raw) := by
  have he:TM2.init Bank.stream raw=input raw := by
    change (⟨_,none,Function.update default Bank.stream raw⟩:Cfg)=_
    unfold input state
    congr 1
    funext k
    cases k with
    | record side f=>cases side <;> rfl
    | _=>rfl
  rw [←he]
  exact trCfg_init (Γ:=Alphabet) (Λ:=Phase) (σ:=Register) Bank.stream raw

theorem recordsWire_length (w M:ℕ) (bs:List Record) (h:∀b∈bs,b.payload.length≤M) :
    (recordsWire w bs).length≤bs.length*(4*w+2*M+4)+1 := by
  induction bs with
  | nil=>simp [recordsWire]
  | cons b bs ih=>
    have hp:=h b (by simp)
    have hh:=ih (fun c hc=>h c (by simp [hc]))
    simp only [recordsWire,List.length_cons,List.length_append,BestLoad.wire,BestLoad.word,FieldParse.wire,bits_length,List.length_replicate,Nat.add_mul,one_mul]
    omega

def ordinaryClock (u M count:ℕ):ℕ:=
  let n:=scanClock u M count
  let size:=(count+1)*(4*(2*u+1)+2*M+4)+1
  n*(1+3*(2*(size+n*3)+3))

theorem encoded_scan_one_tape (u M:ℕ) (a:Record) (bs:List Record) (ha:Good u M a) (hbs:∀b∈bs,Good u M b) :
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤ordinaryClock u M bs.length,
      TrCfg (state none (some false) (clean [] (BestLoad.word (2*u+1) (bs.foldl pick a)) (fun _=>[]))) z ∧
      Ticks (TM1.step (tr machine)) t (tapeInput (scanWire u a bs)) z := by
  obtain ⟨n,hn,ht⟩:=encoded_scan u M a bs ha hbs
  have hsize:(scanWire u a bs).length≤(bs.length+1)*(4*(2*u+1)+2*M+4)+1 := by
    apply recordsWire_length
    intro b h
    rcases List.mem_cons.mp h with rfl|h
    · exact ha.2.2.2
    · exact (hbs b h).2.2.2
  have hb:Bounded (input (scanWire u a bs)).stk ((bs.length+1)*(4*(2*u+1)+2*M+4)+1) := by
    intro k
    cases k with
    | stream=>exact hsize
    | record side f=>cases side <;> simp [input,state,clean]
    | _=>simp [input,state,clean]
  obtain ⟨z,t,hclock,hrel,htr⟩:=translate_run machine ht (input_related _) _ 3 hb stack_calls
  refine ⟨z,t,hclock.trans ?_,hrel,htr⟩
  unfold ordinaryClock
  exact Nat.mul_le_mul hn (by omega)

end SharpSparseBases.Algorithm.Binary.BestScan
