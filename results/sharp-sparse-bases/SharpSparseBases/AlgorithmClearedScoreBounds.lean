module
public import SharpSparseBases.AlgorithmClearedScore

/-! Exact polynomial scalar widths for the actual cleared source scores.
If every literal multiplier numerator magnitude/denominator is bounded
by 2^A, each cleared weight is at most 2^(A times the term count).
Each positive or negative subtotal has at most the term-count many
nonnegative products. No intermediate unlimited-precision unit cost. -/
@[expose] public section
namespace SharpSparseBases.Algorithm

theorem multiplierDen_bound {α : Type} (ts : List (CoefficientTerm α)) (A : ℕ)
    (h : ∀ t∈ts,t.multiplier.den≤2^A) :
    multiplierDen ts≤2^(ts.length*A) := by
  induction ts with
  | nil=>simp [multiplierDen]
  | cons t ts ih=>
    change t.multiplier.den*multiplierDen ts≤2^((ts.length+1)*A)
    rw [Nat.add_mul,one_mul,pow_add,mul_comm (2^(ts.length*A))]
    exact Nat.mul_le_mul (h t (by simp)) (ih (fun t ht=>h t (by simp [ht])))

theorem clearedTerms_length {α : Type} (ts : List (CoefficientTerm α)) :
    (clearedTerms ts).length=ts.length := by
  induction ts <;> simp [clearedTerms, *]

theorem clearedTerms_weight {α : Type} (ts : List (CoefficientTerm α)) (A : ℕ)
    (hn : ∀ t∈ts,t.multiplier.num.natAbs≤2^A)
    (hd : ∀ t∈ts,t.multiplier.den≤2^A) :
    ∀ p∈clearedTerms ts,p.1.natAbs≤2^(ts.length*A) := by
  induction ts with
  | nil=>simp [clearedTerms]
  | cons t ts ih=>
    intro p hp
    rw [clearedTerms,List.mem_cons] at hp
    simp only [List.length_cons,Nat.add_mul,one_mul,pow_add]
    rcases hp with rfl|hp
    · rw [Int.natAbs_mul,Int.natAbs_natCast,mul_comm]
      exact Nat.mul_le_mul (multiplierDen_bound ts A (fun x hx=>hd x (by simp [hx])))
        (hn t (by simp))
    · obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_le_mul (ih (fun x hx=>hn x (by simp [hx]))
        (fun x hx=>hd x (by simp [hx])) q hq) (hd t (by simp))

theorem clearedTerms_member {α : Type} (ts : List (CoefficientTerm α)) :
    ∀ p∈clearedTerms ts,p.2∈ts := by
  induction ts with
  | nil=>simp [clearedTerms]
  | cons t ts ih=>
    intro p hp
    rw [clearedTerms,List.mem_cons] at hp
    rcases hp with rfl|hp
    · simp
    · obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
      exact List.mem_cons_of_mem _ (ih q hq)

private theorem sum_le_length_mul {β : Type} (xs : List β) (f : β→ℕ) (M : ℕ)
    (h : ∀ x∈xs,f x≤M) : (xs.map f).sum≤xs.length*M := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
    have he:=ih (fun x hx=>h x (by simp [hx]))
    have hx:=h x (by simp)
    omega

def clearedWidth (n A C : ℕ) : ℕ := n*A+C+n+1

theorem scoreParts_fits {α : Type} (ts : List (CoefficientTerm α)) (pre : List α)
    (ss : List (List α)) (A C : ℕ)
    (hn : ∀ t∈ts,t.multiplier.num.natAbs≤2^A)
    (hd : ∀ t∈ts,t.multiplier.den≤2^A)
    (hc : ∀ t∈ts,coefficientCount t pre ss≤2^C) :
    (scoreParts (clearedTerms ts) pre ss).1<2^(clearedWidth ts.length A C) ∧
    (scoreParts (clearedTerms ts) pre ss).2<2^(clearedWidth ts.length A C) := by
  have hterm : ∀ p∈clearedTerms ts,p.1.natAbs*coefficientCount p.2 pre ss≤2^(ts.length*A+C) := by
    intro p hp
    rw [pow_add]
    exact Nat.mul_le_mul (clearedTerms_weight ts A hn hd p hp)
      (hc p.2 (clearedTerms_member ts p hp))
  have hpos := sum_le_length_mul (clearedTerms ts)
      (fun p=>if 0≤p.1 then p.1.natAbs*coefficientCount p.2 pre ss else 0)
      (2^(ts.length*A+C)) (by intro p hp;split <;> first | exact hterm p hp | exact Nat.zero_le _)
  have hneg := sum_le_length_mul (clearedTerms ts)
      (fun p=>if 0≤p.1 then 0 else p.1.natAbs*coefficientCount p.2 pre ss)
      (2^(ts.length*A+C)) (by intro p hp;split <;> first | exact hterm p hp | exact Nat.zero_le _)
  rw [clearedTerms_length] at hpos hneg
  have hlen' (n : ℕ) : n≤2^n := by
    induction n with
    | zero=>decide
    | succ n ih=>
      rw [pow_succ]
      have h : 0<2^n:=Nat.pow_pos (by decide)
      omega
  have hlen:=hlen' ts.length
  have hb := Nat.mul_le_mul_right (2^(ts.length*A+C)) hlen
  rw [←pow_add] at hb
  have he : 2^(ts.length+(ts.length*A+C))<2^(clearedWidth ts.length A C) := by
    apply Nat.pow_lt_pow_right (by decide)
    unfold clearedWidth
    omega
  exact ⟨hpos.trans_lt (hb.trans_lt he),hneg.trans_lt (hb.trans_lt he)⟩

end SharpSparseBases.Algorithm
