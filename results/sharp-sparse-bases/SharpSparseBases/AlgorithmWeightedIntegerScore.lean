module
public import SharpSparseBases.AlgorithmMachineWeightedTagSource
public import SharpSparseBases.AlgorithmClearedScore

/-! Exact positive integer rescaling of the manuscript weighted score.
The J/K means have one common sample count N^b; their integer
numerators are computed by the same actual coefficient DP. Thus a
common denominator can be removed without rational normalization or
changing any conditional score ordering. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedIntegerScore
open SharpSparseBases.Algorithm
open WeightedGreedy WeightedMarked
def integral {α : Type} (ts : List (CoefficientTerm α)) : Prop :=
  ∀ t∈ts, ∃ z:ℤ,t.multiplier=(z:ℚ)
theorem integral_ofFn {α : Type} {n : ℕ} (f : Fin n→CoefficientTerm α)
    (h : ∀ i,∃ z:ℤ,(f i).multiplier=(z:ℚ)) : integral (List.ofFn f) := by
  intro t ht;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ht;exact h i
theorem integral_flatten {α : Type} (ts : List (List (CoefficientTerm α)))
    (h : ∀ xs∈ts,integral xs) : integral ts.flatten := by
  intro t ht;obtain ⟨xs,hxs,ht⟩:=List.mem_flatten.mp ht;exact h xs hxs t ht
theorem integral_scale {α : Type} (a : ℤ) (ts : List (CoefficientTerm α)) (h : integral ts) :
    integral (scaleTerms (a:ℚ) ts) := by
  intro t ht;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ht
  obtain ⟨z,hz⟩:=h x hx;exact ⟨a*z,by simp [scaleTerm,hz]⟩
theorem integral_append {α : Type} {xs ys : List (CoefficientTerm α)}
    (hx : integral xs) (hy : integral ys) : integral (xs++ys) := by
  intro t ht;rcases List.mem_append.mp ht with h|h
  · exact hx t h
  · exact hy t h
theorem integral_penalty {N C b : ℕ} (k : ℕ) (I : Finset (Fin N))
    (marks : Fin N→Finset (Fin C)) : integral (penaltyTerms (b:=b) k I marks) := by
  unfold penaltyTerms
  apply integral_flatten
  intro xs hx;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx
  apply integral_flatten
  intro ys hy;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hy
  apply integral_flatten
  intro zs hz;obtain ⟨a,rfl⟩:=List.mem_ofFn.mp hz
  apply integral_ofFn
  intro d
  by_cases h:i<j ∧ ¬Disjoint (marks a) (marks d)
  · exact ⟨1,by simp [pairTerm,pairScoreTerm,h]⟩
  · exact ⟨0,by simp [pairTerm,pairScoreTerm,h]⟩
theorem integral_jrow {N C b : ℕ} (g k : ℕ) (I : Finset (Fin N))
    (marks : Fin N→Finset (Fin C)) : integral (JrowTerms (b:=b) g k I marks) := by
  unfold JrowTerms
  apply integral_append (xs:=[hitScoreTerm I k ((g:ℚ)*k)])
  · intro t ht;have he:=List.mem_singleton.mp ht;subst t;exact ⟨(g:ℤ)*k,by simp [hitScoreTerm]⟩
  · have h:=integral_scale (-((g:ℤ)*k)) _ (integral_penalty (b:=b) k I marks)
    simpa [scaleTerms] using h
theorem integral_J {N C R b : ℕ} (g k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) : integral (Jterms (b:=b) g k I marks) := by
  unfold Jterms
  apply integral_flatten
  intro xs hx;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx
  exact integral_jrow g k (I i) (marks i)
theorem integral_K {N C R b : ℕ} (k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) : integral (Kterms (b:=b) k I marks) := by
  unfold Kterms
  apply integral_flatten
  intro xs hx;obtain ⟨c,rfl⟩:=List.mem_ofFn.mp hx
  apply integral_flatten
  intro ys hy;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hy
  apply integral_ofFn
  intro j
  exact ⟨1,by simp [pairedScoreTerm]⟩
theorem integral_den {α : Type} {ts : List (CoefficientTerm α)} (h : integral ts) :
    ∀ t∈ts,t.multiplier.den=1 := by
  intro t ht;obtain ⟨z,hz⟩:=h t ht;rw [hz];simp
theorem multiplierDen_one {α : Type} (ts : List (CoefficientTerm α)) (h : integral ts) :
    multiplierDen ts=1 := by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>
    have h₁:=integral_den h t (by simp)
    have h₂ : integral ts:=fun t ht=>h t (by simp [ht])
    change t.multiplier.den*multiplierDen ts=1
    rw [h₁,ih h₂]
theorem scoreNumerator_value {α : Type} (ts : List (CoefficientTerm α)) (pre : List α)
    (ss : List (List α)) (h : integral ts) (hs : AllNonempty ss) :
    (numeratorSum (clearedTerms ts) pre ss:ℚ)=evalScore ts pre ss*(sampleSize ss:ℚ) := by
  rw [clearedScore_value _ _ _ hs,multiplierDen_one ts h];simp
def Jnum {R C N : ℕ} (b g k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) : ℤ:=numeratorSum (clearedTerms (Jterms g k I marks)) [] (columnSupports b N)
def Knum {R C N : ℕ} (b k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) : ℤ:=numeratorSum (clearedTerms (Kterms k I marks)) [] (columnSupports b N)
theorem Jnum_value {R C N : ℕ} (b g k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (hN : 0<N) :
    (Jnum b g k I marks:ℚ)=Jmean b g k I marks*(N:ℚ)^b := by
  rw [Jnum,scoreNumerator_value _ _ _ (integral_J g k I marks) (columnSupports_nonempty b N hN),columnSample_size]
  simp [Jmean]
theorem Knum_value {R C N : ℕ} (b k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (hN : 0<N) :
    (Knum b k I marks:ℚ)=Kmean b k I marks*(N:ℚ)^b := by
  rw [Knum,scoreNumerator_value _ _ _ (integral_K k I marks) (columnSupports_nonempty b N hN),columnSample_size]
  simp [Kmean]
def terms {R C N : ℕ} (b g k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) : List (CoefficientTerm (ColumnToken b N)) :=
  scaleTerms ((2*Knum b k I marks:ℤ):ℚ) (Jterms g k I marks)++
  scaleTerms ((-Jnum b g k I marks:ℤ):ℚ) (Kterms k I marks)
theorem terms_integral {R C N : ℕ} (b g k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) : integral (terms b g k I marks) := by
  exact integral_append (integral_scale _ _ (integral_J g k I marks)) (integral_scale _ _ (integral_K k I marks))
theorem scale_comp {α : Type} (a c : ℚ) (ts : List (CoefficientTerm α)) :
    scaleTerms a (scaleTerms c ts)=scaleTerms (a*c) ts := by
  simp [scaleTerms,List.map_map,Function.comp_def,scaleTerm,mul_assoc]
theorem terms_exact {R C N : ℕ} (b g k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (hN : 0<N) :
    terms b g k I marks=scaleTerms ((N:ℚ)^b) (signedTerms b g k I marks) := by
  unfold terms signedTerms
  rw [show ((2*Knum b k I marks:ℤ):ℚ)=2*(Knum b k I marks:ℚ) by push_cast;ring,
    show ((-Jnum b g k I marks:ℤ):ℚ)=-(Jnum b g k I marks:ℚ) by push_cast; rfl,
    Jnum_value _ _ _ _ _ hN,Knum_value _ _ _ _ hN]
  unfold scaleTerms
  rw [List.map_append]
  change scaleTerms (2*(Kmean b k I marks*(N:ℚ)^b)) (Jterms g k I marks)++
    scaleTerms (-(Jmean b g k I marks*(N:ℚ)^b)) (Kterms k I marks)=
    scaleTerms ((N:ℚ)^b) (scaleTerms (2*Kmean b k I marks) (Jterms g k I marks))++
    scaleTerms ((N:ℚ)^b) (scaleTerms (-Jmean b g k I marks) (Kterms k I marks))
  rw [scale_comp,scale_comp]
  congr 2 <;> ring
theorem eval_scale {α : Type} (a : ℚ) (ts : List (CoefficientTerm α)) (pre : List α) (ss : List (List α)) :
    evalScore (scaleTerms a ts) pre ss=a*evalScore ts pre ss := by
  induction ts with
  | nil=>simp [scaleTerms,evalScore]
  | cons t ts ih=>
    change a*t.multiplier*evalCoefficient t.factors t.caps t.query pre ss+evalScore (scaleTerms a ts) pre ss=
      a*(t.multiplier*evalCoefficient t.factors t.caps t.query pre ss+evalScore ts pre ss)
    rw [ih];ring
theorem score_exact {R C N : ℕ} (b g k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (hN : 0<N) (pre : List (ColumnToken b N))
    (ss : List (List (ColumnToken b N))) :
    evalScore (terms b g k I marks) pre ss=(N:ℚ)^b*evalScore (signedTerms b g k I marks) pre ss := by
  rw [terms_exact _ _ _ _ _ hN,eval_scale]
theorem score_order {R C N : ℕ} (b g k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (hN : 0<N) (pre₁ pre₂ : List (ColumnToken b N))
    (ss : List (List (ColumnToken b N))) :
    evalScore (terms b g k I marks) pre₁ ss≤evalScore (terms b g k I marks) pre₂ ss ↔
      evalScore (signedTerms b g k I marks) pre₁ ss≤evalScore (signedTerms b g k I marks) pre₂ ss := by
  rw [score_exact _ _ _ _ _ hN,score_exact _ _ _ _ _ hN]
  exact mul_le_mul_iff_right₀ (by positivity)
  

def descriptors {R C N : ℕ} (b g k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) : List (WeightedTagSource.Descr b N) :=
  (WeightedTagSource.jterms g k I marks).map (WeightedTagSource.scale ((2*Knum b k I marks:ℤ):ℚ))++
  (WeightedTagSource.kterms k I marks).map (WeightedTagSource.scale ((-Jnum b g k I marks:ℤ):ℚ))
theorem descriptors_exact {R C N : ℕ} (b g k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) :
    (descriptors b g k I marks).map WeightedTagSource.term=terms b g k I marks := by
  simp only [descriptors,terms,List.map_append,WeightedTagSource.map_scale,WeightedTagSource.jterms_exact,WeightedTagSource.kterms_exact]
theorem denominator_words {α : Type} (ts : List (CoefficientTerm α)) (h : integral ts) :
    ts.map (fun t=>t.multiplier.den)=List.replicate ts.length 1 := by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>
    have ht:=integral_den h t (by simp)
    have h' : integral ts:=fun t ht=>h t (by simp [ht])
    simp [ht,ih h',List.replicate_succ]
theorem source_denominators {R C N : ℕ} (b g k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) :
    (terms b g k I marks).map (fun t=>t.multiplier.den)=List.replicate (terms b g k I marks).length 1 :=
  denominator_words _ (terms_integral b g k I marks)

end SharpSparseBases.Algorithm.Binary.WeightedIntegerScore
