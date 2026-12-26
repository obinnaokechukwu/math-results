module
public import SharpSparseBases.AlgorithmMachineRawPrepSource

/-! Explicit polynomial ordinary bit-time for the whole raw coefficient
preparation prefix: caps enumeration, compact factor/key cursors,
source address actions, real requested degree scan. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawCompactPrep
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)

def actionCount (D F : ℕ) : ℕ := F*(3*D+2)
def sourceActionLen (b w d M D F : ℕ) : ℕ :=
  actionCount D F*AddressAction.rawActionMajorant b w d M+2
def packetLen (w D : ℕ) : ℕ := D*w+3*w+4
def outputLen (w M D F : ℕ) : ℕ := 1+actionCount D F*(M*packetLen w D+1)
def actionBudget (b w d M D F : ℕ) : ℕ :=
  sourceActionLen b w d M D F+outputLen w M D F+M*packetLen w D+CompactKeyTable.rawLen b d D+2*w
def perTerm (b w d D : ℕ) : ℕ := (4*b+2)*d+3+(D+1)*(4*d*b+4*w+20)+2*w+3*w+15
def perTick (b w d M D F : ℕ) : ℕ :=
  let B:=actionBudget b w d M D F
  let P:=perTerm b w d D
  2*B+3*w+5+1+P+10*(2*B+3*P+1)+1
def actionTotal (b w d M D F : ℕ) : ℕ := actionCount D F*(M*perTick b w d M D F+4)+3
def queryBound (b w d D : ℕ) : ℕ := (3*b+2)*d+9+D*(4*(d*b)+2*w+7)+5
def prepBound (b w d M D F : ℕ) : ℕ :=
  CompactKeyTable.keyMajorant b d D+CompactFactor.priceBound b w d M D F+
    actionTotal b w d M D F+(2*w+3)+queryBound b w d D+1

private theorem base_length (caps : Degree) : (baseTable caps).length=(degrees caps).length := by simp [baseTable]

theorem actionPrice_bound (b w M : ℕ) (caps : Degree) (fs : List Factor)
    (hc : ∀ x∈caps,x<2^b)
    (hf : ∀ f∈fs,∀ m∈f,m.1.length=caps.length ∧ ∀ x∈m.1,x<2^b)
    (hM : ∀ f∈fs,f.length≤M) :
    AddressAction.price b w (baseTable caps) (AddressAction.factorActions caps fs) [false]≤
      actionTotal b w caps.length M (degrees caps).length fs.length := by
  let d:=caps.length
  let D:=(degrees caps).length
  let F:=fs.length
  let as:=AddressAction.factorActions caps fs
  let prev:=baseTable caps
  have hD : prev.length=D := base_length caps
  have hA : as.length=actionCount D F := by unfold as actionCount D F;exact AddressAction.factorActions_length caps fs
  have hN : (AddressAction.actionsWire b w as).length≤sourceActionLen b w d M D F :=
    AddressAction.actual_DP_raw_queue_length b w M caps fs hc hf hM
  have hO : [false].length+as.length*AddressAction.chunkMax w M prev≤outputLen w M D F := by
    rw [hA]
    unfold AddressAction.chunkMax AddressAction.packetMax outputLen packetLen
    rw [hD]
    rfl
  have h₁:=AddressAction.price_bound b w d M (sourceActionLen b w d M D F) (outputLen w M D F) prev as [false]
    (AddressAction.factor_sizeOK caps fs M hM) hN hO
  have hq : ∀ q∈degrees caps,q.length≤d := fun q h=> (bounded_info b caps q hc ((mem_degrees caps q).mp h)).1.le
  have hraw : (AddressScan.records (AddressScan.degreeWords b prev)).length≤CompactKeyTable.rawLen b d D := by
    have hh:=CompactKeyTable.rawTable_length b (degrees caps) d D le_rfl hq
    rw [CompactKeyTable.rawTable_source] at hh
    exact hh
  have hB : AddressAction.budgetMajorant b w M (sourceActionLen b w d M D F) (outputLen w M D F) prev≤
      actionBudget b w d M D F := by
    unfold AddressAction.budgetMajorant AddressAction.packetMax actionBudget packetLen
    rw [hD];omega
  have hP : AddressAction.termMajorant b w d prev=perTerm b w d D := by
    unfold AddressAction.termMajorant perTerm;rw [hD]
  have hT : AddressAction.tickMajorant b w d M (sourceActionLen b w d M D F) (outputLen w M D F) prev≤perTick b w d M D F := by
    unfold AddressAction.tickMajorant perTick
    dsimp only
    rw [hP];omega
  have hAM : AddressAction.actionMajorant b w d M (sourceActionLen b w d M D F) (outputLen w M D F) prev≤M*perTick b w d M D F+4 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left M hT) 4
  exact h₁.trans (by
    unfold actionTotal
    rw [←hA]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hAM) 3)

theorem prepPrice_bound (b w M : ℕ) (caps : Degree) (fs : List Factor) (q : Degree)
    (hc : ∀ x∈caps,x<2^b)
    (hf : ∀ f∈fs,∀ m∈f,m.1.length=caps.length ∧ ∀ x∈m.1,x<2^b)
    (hM : ∀ f∈fs,f.length≤M) (hq : BoundedDegree caps q) :
    CompactPrep.prepPrice b w caps fs q≤prepBound b w caps.length M (degrees caps).length fs.length := by
  have hqs : ∀ q∈degrees caps,q.length≤caps.length := fun q h=>(bounded_info b caps q hc ((mem_degrees caps q).mp h)).1.le
  have hq' := (bounded_info b caps q hc hq).1
  have h₁:=CompactKeyTable.keyPrice_bound b (degrees caps) caps.length (degrees caps).length le_rfl hqs
  have h₂:=CompactFactor.scanPrice_bound b w caps.length M (degrees caps).length fs.length
    (degrees caps) fs.reverse le_rfl hqs (by simp)
    (by simpa using hM) (by intro f hF m hm;exact (hf f (by simpa using hF) m hm).1.le)
  have h₃:=actionPrice_bound b w M caps fs hc hf hM
  unfold CompactPrep.prepPrice prepBound queryBound
  rw [hq',base_length]
  omega

def totalBound (b w M : ℕ) (caps : Degree) (F : ℕ) : ℕ :=
  OdometerFromCaps.totalPrice b caps+prepBound b w caps.length M (degrees caps).length F+1
def rawInputBound (b w M : ℕ) (caps : Degree) (F : ℕ) : ℕ :=
  OdometerFromCaps.inputWidth b caps+CompactFactor.factorsBound b w caps.length M F+
    w+CompactBounds.degreeLen b caps.length+3
def boundedClock (b w M : ℕ) (caps : Degree) (F : ℕ) : ℕ :=
  let n:=totalBound b w M caps F
  let L:=rawInputBound b w M caps F
  n*(1+4*(2*(L+4*n)+3))

theorem rawPrice_bound (b w M : ℕ) (caps : Degree) (fs : List Factor) (q : Degree)
    (hc : ∀ x∈caps,x<2^b)
    (hf : ∀ f∈fs,∀ m∈f,m.1.length=caps.length ∧ ∀ x∈m.1,x<2^b)
    (hM : ∀ f∈fs,f.length≤M) (hq : BoundedDegree caps q) :
    rawPrice b w caps fs q≤totalBound b w M caps fs.length := by
  have hh:=prepPrice_bound b w M caps fs q hc hf hM hq
  unfold rawPrice totalBound
  omega

theorem inputLen_bound (b w M : ℕ) (caps : Degree) (fs : List Factor) (q : Degree)
    (hc : ∀ x∈caps,x<2^b)
    (hf : ∀ f∈fs,∀ m∈f,m.1.length=caps.length ∧ ∀ x∈m.1,x<2^b)
    (hM : ∀ f∈fs,f.length≤M) (hq : BoundedDegree caps q) :
    inputLen b w caps fs q≤rawInputBound b w M caps fs.length := by
  have hh:=CompactFactor.factorsWire_bound b w caps.length M fs.length fs.reverse
    (by simp) (by simpa using hM) (by intro f hF m hm;exact (hf f (by simpa using hF) m hm).1.le)
  have hq':=(bounded_info b caps q hc hq).1
  unfold inputLen rawInputBound CompactBounds.degreeLen
  rw [AddressPair.degreeSingle_length,hq']
  omega

theorem raw_source_one_tape_polynomial (b w M : ℕ) (caps : Degree) (fs : List Factor) (q : Degree)
    (hc : ∀ x∈caps,x<2^b)
    (hf : ∀ f∈fs,∀ m∈f,m.1.length=caps.length ∧ ∀ x∈m.1,x<2^b)
    (hM : ∀ f∈fs,f.length≤M) (hq : BoundedDegree caps q) :
    ∃ s : CoeffLoop.Split,CoeffLoop.splitTable q (baseTable caps)=some s ∧
      ∃ z : TapeCfg Alphabet Phase Reg,∃ t≤boundedClock b w M caps fs.length,
      TrCfg (output b w caps fs q) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputLen b w caps fs q) (input b w caps fs q)) z := by
  obtain ⟨s,hs,z,t,ht,hr,hT⟩:=raw_prep_one_tape b w caps fs q hc hf hq
  have h₁:=rawPrice_bound b w M caps fs q hc hf hM hq
  have h₂:=inputLen_bound b w M caps fs q hc hf hM hq
  refine ⟨s,hs,z,t,ht.trans ?_,hr,hT⟩
  unfold rawClock boundedClock
  exact Nat.mul_le_mul h₁ (by omega)

end SharpSparseBases.Algorithm.Binary.RawCompactPrep
