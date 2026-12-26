module
public import SharpSparseBases.AlgorithmMachineScoreClock
import Mathlib.Tactic

/-! Explicit sizes of raw degree/action/score packets from the actual
source Job. These bounds depend polynomially on encoded coordinate
width, dimension, number of degree keys and monomials, factor count,
and accumulator width. No precomputed numeric coefficient is included. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ScoreLoop

private theorem flatMap_bound {α β : Type} (xs : List α) (f : α→List β) (M : ℕ)
    (h : ∀ x∈xs,(f x).length≤M) : (xs.flatMap f).length≤xs.length*M := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have hx:=h x (by simp)
    have hi:=ih (fun x hx=>h x (by simp [hx]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]
    omega

theorem degreePairs_bound (b : ℕ) (q x : Degree) (h : q.length=x.length) :
    (AddressSubtract.degreePairs b q x).length=q.length*(3*b+2)+1 := by
  induction q generalizing x with
  | nil=>cases x <;> simp_all [AddressSubtract.degreePairs]
  | cons a q ih=>
    cases x with
    | nil=>simp at h
    | cons z x=>
      have he:q.length=x.length:=by simpa using h
      simp only [AddressSubtract.degreePairs,List.length_cons,List.length_append]
      rw [AddressSubtract.pairBits_length _ _ (by simp [bits_length]),bits_length,ih _ he,Nat.add_mul,one_mul]
      omega

def rawTermBound (b w d : ℕ) := 2*(d*(3*b+2)+1)+3*w+5

theorem raw_term_bound (b w d : ℕ) (q : Degree) (m : Monomial)
    (hq:q.length≤d) (hm:m.1.length=q.length) :
    (AddressQueueLoop.rawTerm b w q m).length≤rawTermBound b w d := by
  rw [AddressQueueLoop.rawTerm_length]
  unfold AddressQueueLoop.loaderPrice rawTermBound
  rw [degreePairs_bound b q m.1 hm.symm]
  have hh:=Nat.mul_le_mul_right (3*b+2) hq
  omega

def Job.queueBound (j : Job) : ℕ :=
  j.factors.length*(3*j.D+2)*(j.M*rawTermBound j.b j.width j.caps.length+3)+2

theorem Job.queue_bound (j : Job) (h : j.Valid) : j.queue.length≤j.queueBound := by
  obtain ⟨_,hmon,_,_,hM,_,_⟩:=h
  let as:=AddressAction.factorActions j.caps j.factors
  let B:=j.M*rawTermBound j.b j.width j.caps.length+3
  have hh : ∀ a∈as,(AddressAction.actionWire j.b j.width a).length≤B := by
    intro a ha
    obtain ⟨f,hf,ha⟩:=List.mem_flatMap.mp ha
    rw [List.mem_append] at ha
    rcases ha with ha|ha
    · rw [AddressAction.rowActions,List.mem_cons] at ha
      rcases ha with rfl|ha
      · simp [AddressAction.actionWire,B]
      · obtain ⟨q,hq,ha⟩:=List.mem_flatMap.mp ha
        have hq' := (boundedDegree_length j.caps q ((mem_degrees _ _).mp (List.mem_reverse.mp hq))).le
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl
        · simp [AddressAction.actionWire,B]
        · have he := flatMap_bound f.reverse (AddressQueueLoop.rawTerm j.b j.width q)
              (rawTermBound j.b j.width j.caps.length) (by
                intro m hm
                have hmq: m.1.length=q.length:=
                  (hmon f hf m (List.mem_reverse.mp hm)).1.trans
                    (boundedDegree_length j.caps q ((mem_degrees _ _).mp (List.mem_reverse.mp hq))).symm
                exact raw_term_bound _ _ _ _ _ hq' hmq)
          rw [List.length_reverse] at he
          have hlen:=Nat.mul_le_mul_right (rawTermBound j.b j.width j.caps.length) (hM f hf)
          simp only [AddressAction.actionWire,AddressQueueLoop.rawQueue,List.length_cons,List.length_append]
          dsimp [B]
          omega
        · simp [AddressAction.actionWire,B]
    · simp at ha
      subst a
      simp [AddressAction.actionWire,B]
  have H:=flatMap_bound as (AddressAction.actionWire j.b j.width) B hh
  unfold Job.queueBound
  simp only [Job.queue,AddressAction.actionsWire,List.length_append,List.length_cons,List.length_nil]
  have H':as.length*(j.M*rawTermBound j.b j.width j.caps.length+3)=
      j.factors.length*(3*j.D+2)*(j.M*rawTermBound j.b j.width j.caps.length+3) := by
    unfold as Job.D
    rw [factorActions_length]
  change (as.flatMap (AddressAction.actionWire j.b j.width)).length+2≤_
  rw [←H']
  exact Nat.add_le_add_right H 2

theorem Job.table_length (j : Job) :
    j.table.length=j.D*(j.caps.length*j.b+1)+1 := by
  unfold Job.table Job.D AddressScan.degreeWords AddressScan.records baseTable
  simp only [List.length_append,List.length_singleton,List.flatMap_map,List.length_flatMap,List.map_map]
  have he : ∀ x∈degrees j.caps,
      (true::AddressScan.encodeDegree j.b x).length=j.caps.length*j.b+1 := by
    intro q hq
    rw [List.length_cons,AddressScan.encodeDegree_length,
      boundedDegree_length j.caps q ((mem_degrees _ _).mp hq)]
  have hm : (degrees j.caps).map (fun x=>(true::AddressScan.encodeDegree j.b x).length)=
      List.replicate (degrees j.caps).length (j.caps.length*j.b+1) :=
    List.map_eq_replicate_iff.mpr he
  change ((degrees j.caps).map (fun x=>(true::AddressScan.encodeDegree j.b x).length)).sum+1=_
  rw [hm,List.sum_replicate]
  simp

theorem offset_lt_length (q : Degree) (keys : List Degree) (i : ℕ)
    (h : CoeffLoop.degreeOffset q keys=some i) : i<keys.length := by
  induction keys generalizing i with
  | nil=>simp [CoeffLoop.degreeOffset] at h
  | cons k ks ih=>
    by_cases hk:k=q
    · simp [CoeffLoop.degreeOffset,hk] at h
      subst i
      simp
    · rw [CoeffLoop.degreeOffset,ite_eq_right hk] at h
      cases ho:CoeffLoop.degreeOffset q ks with
      | none=>simp [ho] at h
      | some n=>
        simp [ho] at h
        have hn:=ih n ho
        simp;omega

theorem Job.offset_bound (j : Job) (h : j.Valid) : j.offset≤j.D*j.width := by
  exact Nat.mul_le_mul_right _ (offset_lt_length j.query (degrees j.caps) j.index h.2.2.2.2.2.1).le

theorem Job.packet_length (j : Job) :
    (ScorePacket.wire j.fields).length=
      2*(j.D+j.width+j.offset+j.width+j.pad+j.accWidth+j.queue.length+j.table.length+1)+9 := by
  simp [ScorePacket.wire,ScorePacket.bitField_length,Job.fields,bits_length ]
  omega

end SharpSparseBases.Algorithm.Binary.ScoreLoop
