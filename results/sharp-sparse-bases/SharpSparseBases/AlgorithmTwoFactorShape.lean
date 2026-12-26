module
public import SharpSparseBases.AlgorithmTwoFactor
public import SharpSparseBases.AlgorithmFrameWidth
public import SharpSparseBases.AlgorithmTrialBounds
public import SharpSparseBases.AlgorithmTwoWitness
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm

theorem multiplicityW_shape (kind:ColumnKind) (n:ℕ) :
    (multiplicityW kind n).length≤2 ∧ ∀ m∈multiplicityW kind n,
      m.1.length=1 ∧ (∀ e∈m.1,e≤1) ∧ m.2≤n+1 := by
  cases kind <;> simp [multiplicityW]

theorem factorialWeight_le_factorial (l i:ℕ) : factorialWeight l i≤l.factorial := Nat.div_le_self _ _

theorem firstMultiplicityFactor_shape (l f:ℕ) (kind:ColumnKind) :
    (firstMultiplicityFactor l f kind).length≤2*(l+1) ∧
    ∀ m∈firstMultiplicityFactor l f kind,m.1.length=2 ∧
      (∀ e∈m.1,e≤max l 1) ∧ m.2≤l.factorial*(f+l+1)^2 := by
  constructor
  · unfold firstMultiplicityFactor
    apply (flatMap_length_bound _ _ 2 ?_).trans
    · simp [Nat.mul_comm]
    · intro i hi
      simpa using (multiplicityW_shape kind (f+i)).1
  · intro m hm
    unfold firstMultiplicityFactor at hm
    obtain ⟨i,hi,hm⟩:=List.mem_flatMap.mp hm
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hm
    obtain ⟨hplen,hpexp,hpw⟩:=(multiplicityW_shape kind (f+i)).2 p hp
    have hil:i≤l:=by have :=List.mem_range.mp hi;omega
    refine ⟨by simp [hplen],?_,?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact hil.trans (le_max_left _ _)
      · exact (hpexp e he).trans (le_max_right _ _)
    · have hbound:f+i+1≤(f+l+1)^2:=by
        have h1:1≤f+l+1:=by omega
        have h2:f+l+1≤(f+l+1)^2:=by nlinarith
        omega
      exact Nat.mul_le_mul (factorialWeight_le_factorial _ _) (hpw.trans hbound)

theorem pairMultiplicityFactor_shape (l f:ℕ) (x y:ColumnKind) :
    (pairMultiplicityFactor l f x y).length≤4*(l+1) ∧
    ∀ m∈pairMultiplicityFactor l f x y,m.1.length=3 ∧
      (∀ e∈m.1,e≤max l 1) ∧ m.2≤l.factorial*(f+l+1)^2 := by
  constructor
  · unfold pairMultiplicityFactor
    apply (flatMap_length_bound _ _ 4 ?_).trans
    · simp [Nat.mul_comm]
    · intro i hi
      apply (flatMap_length_bound _ _ 2 ?_).trans
      · have h: (multiplicityW x (f+i)).length≤2:=(multiplicityW_shape x (f+i)).1
        omega
      · intro m hm
        simpa using (multiplicityW_shape y (f+i)).1
  · intro m hm
    unfold pairMultiplicityFactor at hm
    obtain ⟨i,hi,hm⟩:=List.mem_flatMap.mp hm
    obtain ⟨u,hu,hm⟩:=List.mem_flatMap.mp hm
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hm
    obtain ⟨hul,hue,huw⟩:=(multiplicityW_shape x (f+i)).2 u hu
    obtain ⟨hvl,hve,hvw⟩:=(multiplicityW_shape y (f+i)).2 v hv
    have hil:i≤l:=by have :=List.mem_range.mp hi;omega
    refine ⟨by simp [hul,hvl],?_,?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact hil.trans (le_max_left _ _)
      · rcases List.mem_append.mp he with he|he
        · exact (hue e he).trans (le_max_right _ _)
        · exact (hve e he).trans (le_max_right _ _)
    · have hwi:f+i+1≤f+l+1:=by omega
      rw [pow_two]
      exact (Nat.mul_le_mul (Nat.mul_le_mul (factorialWeight_le_factorial _ _) (huw.trans hwi)) (hvw.trans hwi)).trans_eq (by ring)

theorem htwo_factorial_pow (B:ℕ) : B.factorial≤2^(B*B) := by
  refine (Nat.factorial_le_pow B).trans ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left ((Nat.le_succ B).trans (pow_two_ge_succ B)) B

theorem htwo_weight_bound (l f B:ℕ) (h:f+l≤B) :
    l.factorial*(f+l+1)^2≤2^(B*B+2*B) := by
  rw [pow_add]
  have hf:l.factorial≤2^(B*B):=(Nat.factorial_le (show l≤B by omega)).trans (htwo_factorial_pow B)
  have hn:(f+l+1)^2≤(2^B)^2:=Nat.pow_le_pow_left ((show f+l+1≤B+1 by omega).trans (pow_two_ge_succ B)) 2
  rw [←pow_mul,show B*2=2*B by omega] at hn
  exact Nat.mul_le_mul hf hn

theorem firstMultiplicityFactor_inputFits (l f B:ℕ) (h:f+l≤B) (kind:ColumnKind) :
    (firstMultiplicityFactor l f kind).length≤2^(B+2) ∧
    ∀ m∈firstMultiplicityFactor l f kind,m.1.length=2 ∧
      (∀ e∈m.1,e<2^(B+1)) ∧ m.2≤2^(B*B+2*B) := by
  obtain ⟨hl,hm⟩:=firstMultiplicityFactor_shape l f kind
  refine ⟨hl.trans ?_,?_⟩
  · rw [pow_add]
    have hp:=pow_two_ge_succ B
    norm_num
    omega
  · intro m hmem
    obtain ⟨ha,he,hw⟩:=hm m hmem
    refine ⟨ha,?_,hw.trans (htwo_weight_bound l f B h)⟩
    intro e hex
    have hh:=he e hex
    have hp:=pow_two_ge_succ (B+1)
    omega

theorem pairMultiplicityFactor_inputFits (l f B:ℕ) (h:f+l≤B) (x y:ColumnKind) :
    (pairMultiplicityFactor l f x y).length≤2^(B+2) ∧
    ∀ m∈pairMultiplicityFactor l f x y,m.1.length=3 ∧
      (∀ e∈m.1,e<2^(B+1)) ∧ m.2≤2^(B*B+2*B) := by
  obtain ⟨hl,hm⟩:=pairMultiplicityFactor_shape l f x y
  refine ⟨hl.trans ?_,?_⟩
  · rw [pow_add]
    have hp:=pow_two_ge_succ B
    norm_num
    omega
  · intro m hmem
    obtain ⟨ha,he,hw⟩:=hm m hmem
    refine ⟨ha,?_,hw.trans (htwo_weight_bound l f B h)⟩
    intro e hex
    have hh:=he e hex
    have hp:=pow_two_ge_succ (B+1)
    omega

def htwoCoefficientWidth (N B:ℕ) : ℕ := N*((B+2)+(B*B+2*B))+1

theorem htwo_firstDP_word (l k N B:ℕ) (f:Fin N→ℕ) (x:Fin N→ColumnKind)
    (hf:∀j,f j+l≤B) (q:Degree) (hq:BoundedDegree [l,k-1] q) :
    lookup (coefficientDP [l,k-1] (List.ofFn fun j=>firstMultiplicityFactor l (f j) (x j))) q
      <2^htwoCoefficientWidth N B := by
  have hh:=coefficientDP_word_fits (fs:=List.ofFn fun j=>firstMultiplicityFactor l (f j) (x j))
    (T:=B+2) (W:=B*B+2*B) [l,k-1] q hq
    (fun p hp=>by obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp;exact (firstMultiplicityFactor_inputFits _ _ _ (hf i) _).1)
    (fun p hp m hm=>by obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp;exact ((firstMultiplicityFactor_inputFits _ _ _ (hf i) _).2 m hm).2.2)
  simpa [htwoCoefficientWidth] using hh

theorem htwo_pairDP_word (l k N B:ℕ) (f:Fin N→ℕ) (x y:Fin N→ColumnKind)
    (hf:∀j,f j+l≤B) (q:Degree) (hq:BoundedDegree [l,k-1,k-1] q) :
    lookup (coefficientDP [l,k-1,k-1] (List.ofFn fun j=>pairMultiplicityFactor l (f j) (x j) (y j))) q
      <2^htwoCoefficientWidth N B := by
  have hh:=coefficientDP_word_fits (fs:=List.ofFn fun j=>pairMultiplicityFactor l (f j) (x j) (y j))
    (T:=B+2) (W:=B*B+2*B) [l,k-1,k-1] q hq
    (fun p hp=>by obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp;exact (pairMultiplicityFactor_inputFits _ _ _ (hf i) _ _).1)
    (fun p hp m hm=>by obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp;exact ((pairMultiplicityFactor_inputFits _ _ _ (hf i) _ _).2 m hm).2.2)
  simpa [htwoCoefficientWidth] using hh

theorem htwo_prefix_counts_fits {p l N:ℕ} (pre:Fin p→Fin N) (j:Fin N) :
    occurrenceCount pre j+l≤p+l := by
  unfold occurrenceCount
  have hb: (Finset.univ.filter (fun i:Fin p=>pre i=j)).card≤p:=by simpa using (Finset.card_le_univ (Finset.univ.filter (fun i:Fin p=>pre i=j)))
  omega

theorem htwo_first_table_size (l k:ℕ) (hk:0<k) (fs:List Factor) :
    (coefficientDP [l,k-1] fs).length=(l+1)*k := by
  rw [coefficientDP_length,degrees_length]
  simp [Nat.sub_add_cancel (by omega:1≤k)]

theorem htwo_pair_table_size (l k:ℕ) (hk:0<k) (fs:List Factor) :
    (coefficientDP [l,k-1,k-1] fs).length=(l+1)*k*k := by
  rw [coefficientDP_length,degrees_length]
  simp [Nat.sub_add_cancel (by omega:1≤k),mul_assoc]

end SharpSparseBases.Algorithm
