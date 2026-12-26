module
public import SharpSparseBases.AlgorithmMachineScoreLoopTape

/-! Polynomial majorant of actual physical signed-score job ticks.
Parameter sizes are explicit (raw expanded queue length, table
record length, monomial count, widths, term count). No unit-cost
rational, addressing or implicit list operations. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ScoreLoop

theorem boundedDegree_length (caps q : Degree) (h : BoundedDegree caps q) : q.length=caps.length := by
  induction caps generalizing q with
  | nil=>cases q <;> simp_all [BoundedDegree]
  | cons c cs ih=>
    cases q with
    | nil=>simp [BoundedDegree] at h
    | cons a as=>simp only [BoundedDegree] at h;simp [ih as h.2]

theorem factorActions_size (caps : Degree) (fs : List Factor) (M : ℕ)
    (hM : ∀ f∈fs,f.length≤M) :
    ∀ a∈AddressAction.factorActions caps fs,AddressAction.sizeOK caps.length M a := by
  intro a ha
  obtain ⟨f,hf,ha⟩:=List.mem_flatMap.mp ha
  rw [List.mem_append] at ha
  rcases ha with ha|ha
  · rw [AddressAction.rowActions,List.mem_cons] at ha
    rcases ha with rfl|ha
    · trivial
    · obtain ⟨q,hq,ha⟩:=List.mem_flatMap.mp ha
      have hq' : q∈degrees caps := List.mem_reverse.mp hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl
      · trivial
      · exact ⟨(boundedDegree_length caps q ((mem_degrees _ _).mp hq')).le,hM f hf⟩
      · trivial
  · simp at ha
    subst a
    trivial

theorem factorActions_length (caps : Degree) (fs : List Factor) :
    (AddressAction.factorActions caps fs).length=fs.length*(3*(degrees caps).length+2) := by
  have hr (f : Factor) (qs : List Degree) :
      (AddressAction.rowActions f qs).length=3*qs.length+1 := by
    unfold AddressAction.rowActions AddressAction.rowQueries
    simp [List.length_flatMap,List.sum_replicate]
    omega
  induction fs with
  | nil=>simp [AddressAction.factorActions]
  | cons f fs ih=>
    simp only [AddressAction.factorActions,List.flatMap_cons,List.length_append,List.length_cons]
    change (AddressAction.rowActions f (degrees caps)).length+1+
      (AddressAction.factorActions caps fs).length=_
    rw [hr,ih,Nat.add_mul,one_mul]
    omega

def Job.rawBound (j : Job) : ℕ :=
  let A:=(AddressAction.factorActions j.caps j.factors).length
  let N:=j.queue.length
  let O:=1+A*AddressAction.chunkMax j.width j.M (baseTable j.caps)
  A*AddressAction.actionMajorant j.b j.width j.caps.length j.M N O (baseTable j.caps)+3

theorem Job.addressPrice_bound (j : Job) (h : j.Valid) :
    j.addressPrice≤j.rawBound := by
  unfold Job.rawBound Job.addressPrice
  exact AddressAction.price_bound j.b j.width j.caps.length j.M j.queue.length _
    (baseTable j.caps) (AddressAction.factorActions j.caps j.factors) [false]
    (factorActions_size j.caps j.factors j.M h.2.2.2.2.1) le_rfl (by rfl)

def Job.polynomialBound (j : Job) : ℕ :=
  2+(ScorePacket.wire j.fields).length+1+1+
  (j.rawBound+
    (j.D*(2*j.width+3)+FactorLoop.factorMajorant j.width j.D j.M j.factors.length+
    2*j.offset+3*j.width+12+(2*j.width+j.pad+4)+(20*j.accWidth^2+26*j.accWidth+11)+1)+2)+
    j.retirePrice

theorem Job.price_bound (j : Job) (h : j.Valid) : j.price≤j.polynomialBound := by
  have hb:=j.addressPrice_bound h
  unfold Job.price Job.scorePrice Job.polynomialBound
  omega

theorem price_bound (js : List Job) (H : ℕ) (h : ∀ j∈js,j.Valid ∧ j.polynomialBound≤H) :
    price js≤js.length*H+2 := by
  induction js with
  | nil=>simp [price]
  | cons j js ih=>
    have hj:=h j (by simp)
    have hP:=j.price_bound hj.1
    have hrest:=ih (fun x hx=>h x (by simp [hx]))
    simp only [price,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

def polynomialClock (J H L : ℕ) :=
  let t:=J*H+2
  t*(1+4*(2*(L+t*4)+3))

theorem clock_bound (v : ℕ) (js : List Job) (H : ℕ)
    (h : ∀ j∈js,j.Valid ∧ j.polynomialBound≤H) :
    clock v js≤polynomialClock js.length H (inputLength v js) := by
  have hb:=price_bound js H h
  unfold clock polynomialClock
  exact Nat.mul_le_mul hb (by omega)

end SharpSparseBases.Algorithm.Binary.ScoreLoop
