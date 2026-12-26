module
public import SharpSparseBases.AlgorithmMachineAddressScan
public import SharpSparseBases.AlgorithmMachineCoeffSpecs

/-! Canonical binary degree records, actual first-match address, and
standard one-tape bound from physical degree-table/query/stride owners. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AddressScan
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

def encodeDegree (b : ℕ) (q : Degree) : List Bool := q.flatMap (bits b)

theorem encodeDegree_length (b : ℕ) (q : Degree) :
    (encodeDegree b q).length = q.length*b := by
  induction q with
  | nil => simp [encodeDegree]
  | cons x xs ih =>
    simp only [encodeDegree,List.flatMap_cons,List.length_append,bits_length,List.length_cons]
    change b+(encodeDegree b xs).length=_
    rw [ih,Nat.add_mul,Nat.one_mul,add_comm]

theorem encodeDegree_inj (b : ℕ) {q x : Degree} (hl : q.length=x.length)
    (hq : ∀ t∈q,t<2^b) (hx : ∀ t∈x,t<2^b)
    (he : encodeDegree b q=encodeDegree b x) : q=x := by
  induction q generalizing x with
  | nil => cases x <;> simp_all
  | cons a q ih =>
    cases x with
    | nil => simp at hl
    | cons c x =>
      have h₁ : bits b a=bits b c := by
        have hh:=congrArg (List.take b) he
        simpa [encodeDegree,List.take_append,bits_length] using hh
      have h₂ : a=c := by
        have hh:=congrArg value h₁
        rwa [value_bits (hq a (by simp)),value_bits (hx c (by simp))] at hh
      have h₃ : encodeDegree b q=encodeDegree b x := by
        have hh:=congrArg (List.drop b) he
        simpa [encodeDegree,List.drop_append,bits_length] using hh
      simp only [List.cons.injEq]
      exact ⟨h₂,ih (by simpa using hl) (fun t ht=>hq t (by simp [ht]))
        (fun t ht=>hx t (by simp [ht])) h₃⟩

def degreeWords (b : ℕ) (prev : CoeffTable) : List (List Bool) :=
  prev.map (fun p=>encodeDegree b p.1)

def expected (q : Degree) (prev : CoeffTable) : Bool × ℕ :=
  match CoeffLoop.splitTable q prev with
  | some s => (true,s.pre.length)
  | none => (false,prev.length)

theorem first_eq_split (b : ℕ) (q : Degree) (prev : CoeffTable)
    (hq : ∀ t∈q,t<2^b)
    (h : ∀ p∈prev,p.1.length=q.length ∧ ∀ t∈p.1,t<2^b) :
    first (encodeDegree b q) (degreeWords b prev) = expected q prev := by
  induction prev with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x,v⟩:=p
    have hx:=h (x,v) (by simp)
    have hi:=ih (fun p hp=>h p (by simp [hp]))
    by_cases he : x=q
    · subst x
      simp [degreeWords,first,expected,CoeffLoop.splitTable]
    · have hb : encodeDegree b q≠encodeDegree b x := fun hh =>
        he (encodeDegree_inj b hx.1.symm hq hx.2 hh).symm
      simp only [degreeWords,List.map_cons,first,ite_eq_right hb]
      change ((first (encodeDegree b q) (degreeWords b ps)).1,
        (first (encodeDegree b q) (degreeWords b ps)).2+1)=_
      rw [hi]
      have hh : CoeffLoop.splitTable q ((x,v)::ps) =
          (CoeffLoop.splitTable q ps).map (fun t=>{t with pre:=(x,v)::t.pre}) := by
        rw [CoeffLoop.splitTable,ite_eq_right he]
      simp only [expected,hh]
      cases CoeffLoop.splitTable q ps <;> rfl

def input (b w : ℕ) (q : Degree) (prev : CoeffTable) : Cfg :=
  cfg .row none (records (degreeWords b prev)) (encodeDegree b q) (stride w) [] [] [] []

def output (b w : ℕ) (q : Degree) (prev : CoeffTable) : Cfg :=
  ⟨none, some (expected q prev).1,
    owners (records (degreeWords b prev)) (encodeDegree b q) (stride w)
      [] [] [] (stride ((expected q prev).2*w))⟩

/-- On the actual raw stored exponent records, unary offset and genuine
first-match flag are produced, both query and degree table restored. -/
theorem encoded_address (b w : ℕ) (q : Degree) (prev : CoeffTable)
    (hq : ∀ t∈q,t<2^b)
    (h : ∀ p∈prev,p.1.length=q.length ∧ ∀ t∈p.1,t<2^b) :
    ∃ n≤prev.length*(4*(q.length*b)+2*w+7)+4,
      Ticks (TM2.step machine) n (input b w q prev)
        (cfg (.done (expected q prev).1) none (records (degreeWords b prev))
          (encodeDegree b q) (stride w) [] [] [] (stride ((expected q prev).2*w))) := by
  obtain ⟨n,hn,ht⟩:=scan (encodeDegree b q) (degreeWords b prev) [] [] w none (by
    intro x hx
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hx
    simp [encodeDegree_length,(h p hp).1])
  simp [degreeWords,encodeDegree_length] at hn
  rw [first_eq_split b q prev hq h] at ht
  exact ⟨n,by omega,by simpa [input] using ht⟩


private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ ih ih' => exact ⟨ih,ih'⟩
  | goto _ => exact fun _ => Finset.mem_univ _
  | halt => trivial

instance : Inhabited Phase := ⟨.row⟩

theorem finite_support : ∃ S, TM1.Supports (tr machine) S := by
  have h : TM2.Supports machine Finset.univ := ⟨Finset.mem_univ _,fun _ _ => stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

theorem records_length_ge (xs : List (List Bool)) : xs.length≤(records xs).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [records,List.length_flatMap] at ih ⊢
    omega

def inputLength (b w : ℕ) (q : Degree) (prev : CoeffTable) : ℕ :=
  (records (degreeWords b prev)).length + (encodeDegree b q).length + w

theorem input_bound (b w : ℕ) (q : Degree) (prev : CoeffTable) :
    Bounded (input b w q prev).stk (inputLength b w q prev) := by
  intro k; cases k <;> simp [input,cfg,owners,stride,inputLength] <;> omega

def addressClock (N : ℕ) : ℕ :=
  let t:=N*(6*N+7)+5
  t*(1+3*(2*(N+t*3)+3))

theorem encoded_address_halts (b w : ℕ) (q : Degree) (prev : CoeffTable)
    (hq : ∀ t∈q,t<2^b)
    (h : ∀ p∈prev,p.1.length=q.length ∧ ∀ t∈p.1,t<2^b) :
    ∃ n≤prev.length*(4*(q.length*b)+2*w+7)+5,
      Ticks (TM2.step machine) n (input b w q prev) (output b w q prev) := by
  obtain ⟨n,hn,ht⟩:=encoded_address b w q prev hq h
  have hstep : TM2.step machine
      (cfg (.done (expected q prev).1) none (records (degreeWords b prev))
          (encodeDegree b q) (stride w) [] [] [] (stride ((expected q prev).2*w))) =
      some (output b w q prev) := rfl
  exact ⟨n+1,by omega,ticks_join ht (ticks_one hstep)⟩

theorem address_one_tape (b w : ℕ) (q : Degree) (prev : CoeffTable)
    (hq : ∀ t∈q,t<2^b)
    (h : ∀ p∈prev,p.1.length=q.length ∧ ∀ t∈p.1,t<2^b) :
    ∃ z : TapeCfg Alphabet Phase Reg, ∃ t≤addressClock (inputLength b w q prev),
      TrCfg (output b w q prev) z ∧
      Ticks (TM1.step (tr machine)) t
        (packedTape (inputLength b w q prev) (input b w q prev)) z := by
  obtain ⟨n,hn,ht⟩:=encoded_address_halts b w q prev hq h
  obtain ⟨z,t,ht',hr,hs⟩:=translate_run machine ht
    (packedTape_related _ _ (input_bound b w q prev)) _ 3 (input_bound b w q prev) stack_calls
  refine ⟨z,t,ht'.trans ?_,hr,hs⟩
  unfold addressClock
  have hl : prev.length≤ inputLength b w q prev := by
    have hg:=records_length_ge (degreeWords b prev)
    have hh : (degreeWords b prev).length=prev.length := by simp [degreeWords]
    rw [hh] at hg
    unfold inputLength
    omega
  have hq' : q.length*b≤ inputLength b w q prev := by
    unfold inputLength
    rw [encodeDegree_length]
    omega
  have hw : w≤ inputLength b w q prev := by unfold inputLength; omega
  have hb : n≤ inputLength b w q prev*(6*inputLength b w q prev+7)+5 :=
    hn.trans (Nat.add_le_add_right (Nat.mul_le_mul hl (by omega)) 5)
  exact Nat.mul_le_mul hb (by omega)

end SharpSparseBases.Algorithm.Binary.AddressScan
