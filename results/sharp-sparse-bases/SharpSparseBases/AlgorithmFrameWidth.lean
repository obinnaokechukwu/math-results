module
public import SharpSparseBases.AlgorithmTermShape
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm

theorem pow_two_ge_succ (n:ℕ): n+1≤2^n := by
  induction n with
  | zero=>decide
  | succ n ih=>rw [pow_succ];omega

theorem sampled_factor_size {α:Type} (f:α→Factor) (pre:List α) (supports:List (List α))
    (N:ℕ) (hsize:∀ a,(f a).length≤9)
    (hsupport:∀s∈supports,s.length≤N) (p:Factor) (hp:p∈aggregate (sampleOf f pre supports)) :
    p.length≤9*(N+1) := by
  unfold aggregate sampleOf at hp
  rw [List.map_append] at hp
  rcases List.mem_append.mp hp with hp|hp
  · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hp
    obtain ⟨a,_,rfl⟩:=List.mem_map.mp hu
    simpa using (hsize a).trans (by omega:9≤9*(N+1))
  · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hp
    obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hu
    have hh:∀ l:List α,(List.map f l).flatten.length≤l.length*9:=by
      intro l
      induction l with
      | nil=>simp
      | cons a s ih=>
        simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_cons,Nat.add_mul]
        have ha:=hsize a
        omega
    exact (hh s).trans (by have :=hsupport s hs;omega)

theorem sampled_factor_weights {α:Type} (f:α→Factor) (pre:List α) (supports:List (List α))
    (hw:∀ a,∀ m∈f a,m.2≤1) (p:Factor) (hp:p∈aggregate (sampleOf f pre supports)) :
    ∀ m∈p,m.2≤1 := by
  unfold aggregate sampleOf at hp
  rw [List.map_append] at hp
  rcases List.mem_append.mp hp with hp|hp
  · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hp
    obtain ⟨a,_,rfl⟩:=List.mem_map.mp hu
    simpa using hw a
  · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hp
    obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hu
    intro m hm
    obtain ⟨q,hq,hm⟩:=List.mem_flatten.mp hm
    obtain ⟨a,_,rfl⟩:=List.mem_map.mp hq
    exact hw a m hm

theorem sampled_aggregate_length {α:Type} (f:α→Factor) (pre:List α) (supports:List (List α)) :
    (aggregate (sampleOf f pre supports)).length=pre.length+supports.length := by
  simp [aggregate,sampleOf]

theorem sampled_denominator_pow {α:Type} (f:α→Factor) (pre:List α) (supports:List (List α))
    (N:ℕ) (hsupport:∀s∈supports,s.length≤N) :
    denominator (sampleOf f pre supports)≤2^(supports.length*N) := by
  rw [denominator_sampleOf]
  unfold sampleSize
  induction supports with
  | nil=>simp
  | cons s ss ih=>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.add_mul,pow_add]
    have hs:=hsupport s (by simp)
    have h2: s.length≤2^N:=hs.trans ((Nat.le_succ N).trans (pow_two_ge_succ N))
    simpa [mul_comm] using Nat.mul_le_mul h2 (ih (fun z hz=>hsupport z (by simp [hz])))

theorem sampled_coefficient_word {α:Type} (t:CoefficientTerm α) (k b N:ℕ)
    (h:t.SmallShape k) (pre:List α) (supports:List (List α))
    (hsupport:∀s∈supports,s.length≤N) (hnum:pre.length+supports.length≤b) :
    conditionalNumerator (sampleOf t.factors pre supports) t.caps t.query<2^(b*(N+4)+1) ∧
    denominator (sampleOf t.factors pre supports)≤2^(b*N) := by
  have hT (p:Factor) (hp:p∈aggregate (sampleOf t.factors pre supports)):p.length≤2^(N+4):=by
    refine (sampled_factor_size _ _ _ N (fun a=>(h.2.2 a).1) hsupport p hp).trans ?_
    rw [pow_add]
    have :=pow_two_ge_succ N
    norm_num
    omega
  have hW (p:Factor) (hp:p∈aggregate (sampleOf t.factors pre supports)):
      ∀ m∈p,m.2≤2^0:=sampled_factor_weights _ _ _ (fun a=>(h.2.2 a).2) p hp
  have hh:=coefficientDP_word_fits t.caps t.query t.bounded hT hW
  simp only [Nat.add_zero,sampled_aggregate_length] at hh
  refine ⟨hh.trans_le (Nat.pow_le_pow_right (by decide) (by gcongr)),?_⟩
  exact (sampled_denominator_pow t.factors pre supports N hsupport).trans
    (Nat.pow_le_pow_right (by decide) (by gcongr;omega))

theorem sampled_coefficient_table {α:Type} (t:CoefficientTerm α) (k b N:ℕ)
    (h:t.SmallShape k) (pre:List α) (supports:List (List α))
    (hsupport:∀s∈supports,s.length≤N) (hnum:pre.length+supports.length≤b) :
    ∀ q, BoundedDegree t.caps q→
      lookup (coefficientDP t.caps (aggregate (sampleOf t.factors pre supports))) q <2^(b*(N+4)+1) := by
  intro q hq
  have hT (p:Factor) (hp:p∈aggregate (sampleOf t.factors pre supports)):p.length≤2^(N+4):=by
    refine (sampled_factor_size _ _ _ N (fun a=>(h.2.2 a).1) hsupport p hp).trans ?_
    rw [pow_add]
    have :=pow_two_ge_succ N
    norm_num
    omega
  have hW (p:Factor) (hp:p∈aggregate (sampleOf t.factors pre supports)):∀ m∈p,m.2≤2^0:=
    sampled_factor_weights _ _ _ (fun a=>(h.2.2 a).2) p hp
  have hh:=coefficientDP_word_fits t.caps q hq hT hW
  simp only [Nat.add_zero,sampled_aggregate_length] at hh
  exact hh.trans_le (Nat.pow_le_pow_right (by decide) (by gcongr))

end SharpSparseBases.Algorithm
