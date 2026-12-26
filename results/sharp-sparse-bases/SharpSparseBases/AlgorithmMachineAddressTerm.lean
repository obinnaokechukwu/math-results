module
public import SharpSparseBases.AlgorithmMachineAddressSubtract
public import SharpSparseBases.AlgorithmMachineAddressPacket

/-! One complete raw exponent address: compute component subtraction,
scan actual stored degrees, omit underflow/missing, and encode accepted
term packet. The three children share physical query, skip, and stride
owners. No numeric value from the coefficient row is assumed. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AddressTerm
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler StackLinker

inductive Bank | scan (k : AddressScan.Bank) | raw | difference | multiplier | packetRev | stream
deriving DecidableEq, Repr, Fintype
inductive Phase
  | sub (p : AddressSubtract.Phase) | scan (p : AddressScan.Phase)
  | packet (p : AddressPacket.Phase) | scanStart | accepted | rejected
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg

def subSlot : AddressSubtract.Bank→Bank
  | .input=>.raw | .rev=>.difference | .out=>.scan .query
def subLayout : Layout AddressSubtract.Alphabet Alphabet :=
  ⟨⟨subSlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def scanLayout : Layout AddressScan.Alphabet Alphabet :=
  ⟨⟨Bank.scan,fun _ _ h=>Bank.scan.inj h⟩,fun _=>Equiv.refl Bool⟩
def packetSlot : AddressPacket.Bank→Bank
  | .skip=>.scan .offset | .width=>.scan .stride | .word=>.multiplier | .rev=>.packetRev | .out=>.stream
def packetLayout : Layout AddressPacket.Alphabet Alphabet :=
  ⟨⟨packetSlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def subFinish (r : Reg) : Phase := if r=some true then .scanStart else .rejected
def scanFinish (r : Reg) : Phase := if r=some true then .packet .start else .rejected
def machine : Phase → Stmt
  | .sub p=>relocate subLayout Phase.sub subFinish (AddressSubtract.machine p)
  | .scan p=>relocate scanLayout Phase.scan scanFinish (AddressScan.machine p)
  | .packet p=>relocate packetLayout Phase.packet (fun _=>.accepted) (AddressPacket.machine p)
  | .scanStart=>.load (fun _=>none) (.goto (fun _=>.scan .row))
  | .accepted | .rejected=>.halt

def input (b w : ℕ) (q e : Degree) (prev : CoeffTable) (c : ℕ) (out : List Bool) : Cfg :=
  ⟨some (.sub (.next true)),none,fun
    | .scan .table => AddressScan.records (AddressScan.degreeWords b prev)
    | .scan .stride => AddressScan.stride w
    | .raw => AddressSubtract.degreePairs b q e
    | .multiplier => bits w c
    | .stream => out
    | _=>[]⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by
  cases p with
  | sub p=>rw [machine,relocate_calls]; exact (AddressSubtract.stack_calls p).trans (by decide)
  | scan p=>rw [machine,relocate_calls]; exact AddressScan.stack_calls p
  | packet p=>rw [machine,relocate_calls]; exact AddressPacket.stack_calls p
  | scanStart | accepted | rejected=>decide

private theorem frame_sub {s t : Bank → List Bool} (h : ∀ j, (∀ k, j≠subLayout.slot k)→t j=s j)
    (j : Bank) (ha : j≠.raw) (hb : j≠.difference) (hc : j≠.scan .query) : t j=s j := by
  apply h; intro k; cases k <;> assumption
private theorem frame_scan {s t : Bank → List Bool} (h : ∀ j, (∀ k, j≠scanLayout.slot k)→t j=s j)
    (j : Bank) (hj : ∀ k : AddressScan.Bank,j≠.scan k) : t j=s j := h j hj
private theorem frame_packet {s t : Bank → List Bool} (h : ∀ j, (∀ k, j≠packetLayout.slot k)→t j=s j)
    (j : Bank) (ha : j≠.scan .offset) (hb : j≠.scan .stride) (hc : j≠.multiplier)
    (hd : j≠.packetRev) (he : j≠.stream) : t j=s j := by
  apply h; intro k; cases k <;> assumption

private theorem subtract_degree_fit (b : ℕ) (q e z : Degree) (hl : q.length=e.length)
    (hq : ∀ x∈q,x<2^b) (hz : subtractDegree q e=some z) :
    z.length=q.length ∧ ∀ x∈z,x<2^b := by
  induction q generalizing e z with
  | nil => cases e <;> simp_all [subtractDegree]
  | cons a qs ih =>
    cases e with
    | nil=>simp at hl
    | cons d ds =>
      simp only [subtractDegree] at hz
      split at hz
      · cases ht : subtractDegree qs ds with
        | none=>simp [ht] at hz
        | some zz =>
          simp [ht] at hz
          subst z
          obtain ⟨hn,hf⟩:=ih ds zz (by simpa using hl) (fun x hx=>hq x (by simp [hx])) ht
          refine ⟨by simp [hn],?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl|hx
          · have hh:=hq a (by simp);omega
          · exact hf x hx
      · simp at hz

set_option linter.unusedSimpArgs false in
theorem encoded_term (b w : ℕ) (q e : Degree) (prev : CoeffTable) (c : ℕ) (out : List Bool)
    (hl : q.length=e.length) (hq : ∀ x∈q,x<2^b) (he : ∀ x∈e,x<2^b)
    (hprev : ∀ p∈prev,p.1.length=q.length ∧ ∀ x∈p.1,x<2^b) :
    ∃ n≤(4*b+2)*q.length+3 + (prev.length+1)*(4*q.length*b+4*w+20)+2*w+3*w+15,
      ∃ r s,Ticks (TM2.step machine) n (input b w q e prev c out) ⟨none,r,s⟩ ∧
      s .stream=(match CoeffLoop.makeSpec w prev q (e,c) with
        | some spec=>CoeffLoad.packet spec.pre.length w (bits w c)++out
        | none=>out) ∧
      s (.scan .table)=AddressScan.records (AddressScan.degreeWords b prev) := by
  let start:=input b w q e prev c out
  have hsub:=AddressSubtract.encoded_subtract b q e hl
  have hrel : Related subLayout Phase.sub subFinish (AddressSubtract.input b q e) start := by
    refine ⟨rfl,rfl,?_⟩
    funext k;cases k <;> simp [project,subLayout,subSlot,start,input,AddressSubtract.input,AddressSubtract.cfg,AddressSubtract.owners]
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next subLayout Phase.sub subFinish
    AddressSubtract.machine machine (fun _=>rfl) hsub hrel
  have hquery : s (.scan .query)=(AddressSubtract.rawDiff b q e).1 := by
    have hh:=congrFun hsv AddressSubtract.Bank.out
    change (s (.scan .query)).map id=_ at hh
    simpa [AddressSubtract.output,AddressSubtract.owners] using hh
  have htable : s (.scan .table)=AddressScan.records (AddressScan.degreeWords b prev) :=
    frame_sub hsf _ (by decide) (by decide) (by decide)
  have hstream : s .stream=out := frame_sub hsf _ (by decide) (by decide) (by decide)
  have hsource:=AddressSubtract.rawDiff_source b q e hl hq he
  cases hz : subtractDegree q e with
  | none =>
    have hb : (AddressSubtract.rawDiff b q e).2=false := by simpa [hz] using hsource.1
    have hh : TM2.step machine ⟨some .rejected,some false,s⟩=some ⟨none,some false,s⟩:=rfl
    simp only [AddressSubtract.output,hb,subFinish,reduceCtorEq,ite_false] at hs
    refine ⟨(4*b+2)*q.length+3+1,by omega,some false,s,ticks_join hs (ticks_one hh),?_,htable⟩
    simp [CoeffLoop.makeSpec,hz,hstream]
  | some z =>
    have hb : (AddressSubtract.rawDiff b q e).2=true := by simpa [hz] using hsource.1
    obtain ⟨hql,hzb⟩:=subtract_degree_fit b q e z hl hq hz
    have hquery' : s (.scan .query)=AddressScan.encodeDegree b z := by rw [hquery,hsource.2 z hz]
    have hs' : Ticks (TM2.step machine) ((4*b+2)*q.length+3) start ⟨some .scanStart,some true,s⟩ := by
      simpa [AddressSubtract.output,hb,subFinish] using hs
    have hreset : TM2.step machine ⟨some .scanStart,some true,s⟩ =
        some ⟨some (.scan .row),none,s⟩ := rfl
    have hrel' : Related scanLayout Phase.scan scanFinish (AddressScan.input b w z prev)
        ⟨some (.scan .row),none,s⟩ := by
      refine ⟨rfl,rfl,?_⟩
      funext k
      cases k
      · change (s (.scan .table)).map id=_
        rw [List.map_id]; exact htable
      · change (s (.scan .query)).map id=_
        rw [List.map_id]; exact hquery'
      all_goals
        change (s (.scan _)).map id=_
        rw [List.map_id]
        apply frame_sub hsf <;> decide
    obtain ⟨m,hm,ht⟩:=AddressScan.encoded_address_halts b w z prev hzb
      (fun p hp=>⟨by rw [hql]; exact (hprev p hp).1,(hprev p hp).2⟩)
    obtain ⟨t,ht',htv,htf⟩:=halt_to_next scanLayout Phase.scan scanFinish
      AddressScan.machine machine (fun _=>rfl) ht hrel'
    have htable' : t (.scan .table)=AddressScan.records (AddressScan.degreeWords b prev) := by
      have hh:=congrFun htv AddressScan.Bank.table
      change (t (.scan .table)).map id=_ at hh
      simpa [AddressScan.output,AddressScan.owners] using hh
    have hstream' : t .stream=out := (frame_scan htf _ (by intro k;cases k <;> decide)).trans hstream
    have hc : m≤prev.length*(4*(q.length*b)+2*w+7)+5 := by simpa [hql] using hm
    have hbase:=ticks_join (ticks_join hs' (ticks_one hreset)) ht'
    cases hp : CoeffLoop.splitTable z prev with
    | none =>
      have he' : AddressScan.expected z prev=(false,prev.length) := by simp [AddressScan.expected,hp]
      have hh : TM2.step machine ⟨some .rejected,some false,t⟩=some ⟨none,some false,t⟩:=rfl
      simp only [AddressScan.output,he',scanFinish,reduceCtorEq,ite_false] at hbase
      refine ⟨(4*b+2)*q.length+3+1+m+1,?_ ,some false,t,ticks_join hbase (ticks_one hh),?_,htable'⟩
      · nlinarith
      · simp [CoeffLoop.makeSpec,hz,hp,hstream']
    | some split =>
      have he' : AddressScan.expected z prev=(true,split.pre.length) := by simp [AddressScan.expected,hp]
      have hoff : t (.scan .offset)=AddressScan.stride (split.pre.length*w) := by
        have hh:=congrFun htv AddressScan.Bank.offset
        change (t (.scan .offset)).map id=_ at hh
        simpa [AddressScan.output,AddressScan.owners,he'] using hh
      have hwidth : t (.scan .stride)=AddressScan.stride w := by
        have hh:=congrFun htv AddressScan.Bank.stride
        change (t (.scan .stride)).map id=_ at hh
        simpa [AddressScan.output,AddressScan.owners] using hh
      have hword : t .multiplier=bits w c := (frame_scan htf _ (by intro k;cases k <;> decide)).trans
        (frame_sub hsf _ (by decide) (by decide) (by decide))
      have hrev : t .packetRev=[] := (frame_scan htf _ (by intro k;cases k <;> decide)).trans
        (frame_sub hsf _ (by decide) (by decide) (by decide))
      obtain ⟨r,hpRun⟩:=AddressPacket.encoded_packet (split.pre.length*w) w (bits w c) out (some true)
      let pword:=CoeffLoad.packet (split.pre.length*w) w (bits w c)++out
      have hpHalt : TM2.step AddressPacket.machine
        (AddressPacket.cfg .done r [] [] [] [] pword)=
        some ⟨none,r,AddressPacket.owners [] [] [] [] pword⟩ := rfl
      have hpr:=ticks_join hpRun (ticks_one hpHalt)
      have hrelp : Related packetLayout Phase.packet (fun _=>.accepted)
        (AddressPacket.cfg .start (some true) (List.replicate (split.pre.length*w) false)
          (List.replicate w false) (bits w c) [] out)
        ⟨some (.packet .start),some true,t⟩ := by
        refine ⟨rfl,rfl,?_⟩
        funext k;cases k
        · simpa [project,packetLayout,packetSlot,AddressPacket.cfg,AddressPacket.owners,AddressScan.stride] using hoff
        · simpa [project,packetLayout,packetSlot,AddressPacket.cfg,AddressPacket.owners,AddressScan.stride] using hwidth
        · simpa [project,packetLayout,packetSlot,AddressPacket.cfg,AddressPacket.owners] using hword
        · simpa [project,packetLayout,packetSlot,AddressPacket.cfg,AddressPacket.owners] using hrev
        · simpa [project,packetLayout,packetSlot,AddressPacket.cfg,AddressPacket.owners] using hstream'
      obtain ⟨u,hu,huv,huf⟩:=halt_to_next packetLayout Phase.packet (fun _=>.accepted)
        AddressPacket.machine machine (fun _=>rfl) hpr hrelp
      have hlast : TM2.step machine ⟨some .accepted,r,u⟩=some ⟨none,r,u⟩:=rfl
      simp only [AddressScan.output,he',scanFinish,ite_true] at hbase
      have hfin:=ticks_join (ticks_join hbase hu) (ticks_one hlast)
      have hspl : split.pre.length≤prev.length := by
        have hh:= (CoeffLoop.splitTable_some z prev split hp).1
        rw [hh];simp
      refine ⟨_,?_ ,r,u,hfin,?_,?_⟩
      · simp only [bits_length]
        have hmul:=Nat.mul_le_mul_right w hspl
        nlinarith
      · have hh:=congrFun huv AddressPacket.Bank.out
        change (u .stream).map id=pword at hh
        simpa [pword,CoeffLoop.makeSpec,hz,hp,encodeRow_length] using hh
      · exact (frame_packet huf _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans htable'


open Turing.TM2to1
open CountedTapeShuttle (TapeCfg)

instance : Inhabited Phase := ⟨.sub (.next true)⟩

private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ ih ih' => exact ⟨ih,ih'⟩
  | goto _ => exact fun _ => Finset.mem_univ _
  | halt => trivial

theorem finite_support : ∃ S, TM1.Supports (tr machine) S := by
  have h : TM2.Supports machine Finset.univ := ⟨Finset.mem_univ _,fun _ _ => stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

theorem raw_length (b : ℕ) (q e : Degree) (h : q.length=e.length) :
    (AddressSubtract.degreePairs b q e).length=(3*b+2)*q.length+1 := by
  induction q generalizing e with
  | nil => cases e <;> simp_all [AddressSubtract.degreePairs]
  | cons a qs ih =>
    cases e with
    | nil=>simp at h
    | cons c cs =>
      have hp := AddressSubtract.pairBits_length (bits b a) (bits b c) (by simp [bits_length])
      simp only [bits_length] at hp
      simp only [AddressSubtract.degreePairs,List.length_cons,List.length_append,hp,ih cs (by simpa using h),Nat.mul_succ]
      omega

def inputLength (b w : ℕ) (q e : Degree) (prev : CoeffTable) (out : List Bool) : ℕ :=
  (AddressScan.records (AddressScan.degreeWords b prev)).length +
    (AddressSubtract.degreePairs b q e).length+w+w+out.length

theorem initial_bound (b w : ℕ) (q e : Degree) (prev : CoeffTable) (c : ℕ) (out : List Bool) :
    Bounded (input b w q e prev c out).stk (inputLength b w q e prev out) := by
  intro k
  cases k with
  | scan j => cases j <;> simp [input,inputLength,AddressScan.stride] <;> omega
  | raw => simp [input,inputLength]; omega
  | difference | packetRev => simp [input]
  | multiplier => simp [input,inputLength,bits_length]; omega
  | stream => simp [input,inputLength]

def termClock (N : ℕ) : ℕ :=
  let U:=2*N+3+(N+1)*(8*N+20)+5*N+15
  U*(1+3*(2*(N+3*U)+3))

theorem encoded_term_one_tape (b w : ℕ) (q e : Degree) (prev : CoeffTable) (c : ℕ) (out : List Bool)
    (hl : q.length=e.length) (hq : ∀ x∈q,x<2^b) (he : ∀ x∈e,x<2^b)
    (hprev : ∀ p∈prev,p.1.length=q.length ∧ ∀ x∈p.1,x<2^b) :
    ∃ z : TapeCfg Alphabet Phase Reg, ∃ t≤termClock (inputLength b w q e prev out),
      ∃ r s,TrCfg (⟨none,r,s⟩ : Cfg) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputLength b w q e prev out)
        (input b w q e prev c out)) z ∧
      s .stream=(match CoeffLoop.makeSpec w prev q (e,c) with
        | some spec=>CoeffLoad.packet spec.pre.length w (bits w c)++out
        | none=>out) ∧
      s (.scan .table)=AddressScan.records (AddressScan.degreeWords b prev) := by
  obtain ⟨n,hn,r,s,ht,hs,hrow⟩:=encoded_term b w q e prev c out hl hq he hprev
  let N:=inputLength b w q e prev out
  have hN:=initial_bound b w q e prev c out
  obtain ⟨z,t,ht',hr,hT⟩:=translate_run machine ht
    (packedTape_related _ _ hN) N 3 hN stack_calls
  refine ⟨z,t,ht'.trans ?_,r,s,hr,hT,hs,hrow⟩
  have htab : prev.length≤N := by
    have h:=AddressScan.records_length_ge (AddressScan.degreeWords b prev)
    have hh : (AddressScan.degreeWords b prev).length=prev.length:=by simp [AddressScan.degreeWords]
    rw [hh] at h
    dsimp [N,inputLength];omega
  have hraw : (3*b+2)*q.length+1≤N := by
    dsimp [N,inputLength]
    rw [raw_length b q e hl]
    omega
  have hw : w≤N := by dsimp [N,inputLength];omega
  have hA : (4*b+2)*q.length≤2*N := calc
    _ ≤ (2*(3*b+2))*q.length := Nat.mul_le_mul_right _ (by omega)
    _ = 2*((3*b+2)*q.length) := by ring
    _ ≤ _ := by omega
  have hB : 4*q.length*b≤4*N := by
    have he : b*q.length≤(3*b+2)*q.length := Nat.mul_le_mul_right _ (by omega)
    rw [show 4*q.length*b=4*(b*q.length) by ring];omega
  have hmul : (prev.length+1)*(4*q.length*b+4*w+20)≤(N+1)*(8*N+20) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hbound : n≤2*N+3+(N+1)*(8*N+20)+5*N+15 := by omega
  change n*(1+3*(2*(N+n*3)+3)) ≤ termClock N
  unfold termClock
  exact Nat.mul_le_mul hbound (by omega)

end SharpSparseBases.Algorithm.Binary.AddressTerm
