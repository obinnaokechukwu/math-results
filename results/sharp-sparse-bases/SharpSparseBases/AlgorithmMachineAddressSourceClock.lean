module
public import SharpSparseBases.AlgorithmMachineAddressSource
public import SharpSparseBases.AlgorithmMachineAddressActionClock

/-! Standard one-tape source raw-DP wire generation and polynomial
size of its raw action serialization; raw paired input remains the
physical input rather than an already addressed coefficient stream. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AddressAction
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

private theorem bounded_length (caps q : Degree) (h : BoundedDegree caps q) :
    q.length=caps.length := by
  induction caps generalizing q with
  | nil=>cases q <;> simp_all [BoundedDegree]
  | cons c cs ih=>
    cases q with
    | nil=>simp [BoundedDegree] at h
    | cons x xs=>
      have hh : x≤c ∧ BoundedDegree cs xs:=h
      simp [ih _ hh.2]

theorem factor_sizeOK (caps : Degree) (fs : List Factor) (M : ℕ)
    (hM : ∀ f∈fs,f.length≤M) :
    ∀ a∈factorActions caps fs,sizeOK caps.length M a := by
  intro a ha
  obtain ⟨f,hf',ha⟩:=List.mem_flatMap.mp ha
  rw [List.mem_append] at ha
  rcases ha with ha|ha
  · unfold rowActions at ha
    rcases List.mem_cons.mp ha with rfl|ha
    · trivial
    · obtain ⟨q,hq,ha⟩:=List.mem_flatMap.mp ha
      have hqInfo := bounded_length caps q ((mem_degrees caps q).mp (by simpa using hq))
      simp at ha
      rcases ha with rfl|rfl|rfl
      · trivial
      · exact ⟨hqInfo.le,hM f hf'⟩
      · trivial
  · simp at ha;subst a;trivial

theorem factorActions_length (caps : Degree) (fs : List Factor) :
    (factorActions caps fs).length=fs.length*(3*(degrees caps).length+2) := by
  have hrow (f : Factor) : (rowQueries f (degrees caps)).length=3*(degrees caps).length := by
    unfold rowQueries
    have hh (qs : List Degree) : (qs.flatMap (fun q=>[Action.marker false,Action.entry q f,Action.marker true])).length=3*qs.length := by
      induction qs with
      | nil=>simp
      | cons q qs ih=>simp [ih,Nat.mul_succ]
    rw [hh,List.length_reverse]
  induction fs with
  | nil=>simp [factorActions]
  | cons f fs ih=>
    simp only [factorActions,List.flatMap_cons,List.length_append,List.length_cons]
    change (rowQueries f (degrees caps)).length+1+1+(factorActions caps fs).length=_
    rw [hrow,ih,Nat.add_mul,Nat.one_mul];omega

theorem actual_DP_wire_one_tape (b w M : ℕ) (caps : Degree) (fs : List Factor)
    (hc : ∀ x∈caps,x<2^b)
    (hf : ∀ f∈fs,∀ m∈f,m.1.length=caps.length ∧ ∀ x∈m.1,x<2^b)
    (hM : ∀ f∈fs,f.length≤M) :
    ∃ z : TapeCfg Alphabet Phase Reg,∃ t≤actionClock b w caps.length M (baseTable caps) (factorActions caps fs) [false],
      TrCfg (output [] (AddressScan.records (AddressScan.degreeWords b (baseTable caps))) (FactorLoop.rawDPWire w caps fs)) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape
        (inputLength b w (baseTable caps) (factorActions caps fs) [false])
        (input (actionsWire b w (factorActions caps fs))
          (AddressScan.records (AddressScan.degreeWords b (baseTable caps))) [false] none)) z := by
  obtain ⟨z,t,ht,hr,hT⟩:=actions_one_tape b w caps.length M (baseTable caps) (factorActions caps fs) [false]
    (factor_valid b caps fs hc hf) (factor_sizeOK caps fs M hM)
  rw [emit_factor] at hr
  exact ⟨z,t,ht,hr,hT⟩

/-- Actual expanded raw action encoding has polynomial length in source
degree-table size, dimension, operand widths, factor and term counts. -/
def rawTermMajorant (b w d : ℕ) : ℕ := 2*((3*b+2)*d+1)+3*w+4
def rawActionMajorant (b w d M : ℕ) : ℕ := M*rawTermMajorant b w d+3

private theorem rawQueue_bound (b w d M : ℕ) (q : Degree) (f : Factor)
    (hq : q.length≤d) (hf : f.length≤M) (hlen : ∀ m∈f,m.1.length=q.length) :
    (AddressQueueLoop.rawQueue b w q f).length≤M*rawTermMajorant b w d+1 := by
  have ha : (f.flatMap (AddressQueueLoop.rawTerm b w q)).length≤f.length*rawTermMajorant b w d := by
    induction f with
    | nil=>simp
    | cons m ms ih=>
      have hh:=AddressQueueLoop.rawTerm_length b w q m
      have hl:=hlen m (by simp)
      unfold AddressQueueLoop.loaderPrice at hh
      rw [AddressTerm.raw_length b q m.1 hl.symm] at hh
      have hmult:=Nat.mul_le_mul_left (3*b+2) hq
      have hms := ih (by simp at hf;omega) (fun x hx=>hlen x (by simp [hx]))
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      unfold rawTermMajorant at *;omega
  unfold AddressQueueLoop.rawQueue
  simp only [List.length_append,List.length_singleton]
  exact Nat.add_le_add_right (ha.trans (Nat.mul_le_mul_right _ hf)) 1

theorem actionWire_bound (b w d M : ℕ) (prev : CoeffTable) (a : Action)
    (hv : valid b prev a) (hs : sizeOK d M a) :
    (actionWire b w a).length≤rawActionMajorant b w d M := by
  cases a with
  | marker x=>simp [actionWire,rawActionMajorant]
  | entry q f=>
    obtain ⟨hq,hf⟩:=hs
    have h := rawQueue_bound b w d M q f.reverse hq (by simpa using hf) (by
      intro m hm; exact (hv.2.1 m (by simpa using hm)).1)
    unfold rawActionMajorant
    simp only [actionWire,List.length_cons]
    omega

theorem actionsWire_bound (b w d M : ℕ) (prev : CoeffTable) (as : List Action)
    (hv : ∀ a∈as,valid b prev a) (hs : ∀ a∈as,sizeOK d M a) :
    (actionsWire b w as).length≤as.length*rawActionMajorant b w d M+2 := by
  induction as with
  | nil=>simp [actionsWire]
  | cons a as ih=>
    have h₁:=actionWire_bound b w d M prev a (hv a (by simp)) (hs a (by simp))
    have h₂:=ih (fun x hx=>hv x (by simp [hx])) (fun x hx=>hs x (by simp [hx]))
    simp only [actionsWire,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,
      Nat.add_mul,Nat.one_mul] at h₂ ⊢
    omega

theorem actual_DP_raw_queue_length (b w M : ℕ) (caps : Degree) (fs : List Factor)
    (hc : ∀ x∈caps,x<2^b)
    (hf : ∀ f∈fs,∀ m∈f,m.1.length=caps.length ∧ ∀ x∈m.1,x<2^b)
    (hM : ∀ f∈fs,f.length≤M) :
    (actionsWire b w (factorActions caps fs)).length≤
       fs.length*(3*(degrees caps).length+2)*rawActionMajorant b w caps.length M+2 := by
  have h:=actionsWire_bound b w caps.length M (baseTable caps) (factorActions caps fs)
    (factor_valid b caps fs hc hf) (factor_sizeOK caps fs M hM)
  rwa [factorActions_length] at h

end SharpSparseBases.Algorithm.Binary.AddressAction
