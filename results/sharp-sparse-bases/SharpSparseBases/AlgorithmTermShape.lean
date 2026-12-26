module
public import SharpSparseBases.AlgorithmWeightedChoice
public import SharpSparseBases.AlgorithmCoefficientBounds
public import SharpSparseBases.AlgorithmFraction
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm

def CoefficientTerm.SmallShape {α:Type} (t:CoefficientTerm α) (k:ℕ) : Prop :=
  (t.caps=[k,0] ∨ t.caps=[k,1,k,1]) ∧ t.query=t.caps ∧
    ∀ a, (t.factors a).length≤9 ∧ ∀ m∈t.factors a,m.2≤1

theorem hitFactor_small (a b:Bool) : (hitFactor a b).length≤9 ∧ ∀ m∈hitFactor a b,m.2≤1 := by
  constructor
  · simp [hitFactor]
  · intro m hm
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hm
    fin_cases i <;> cases a <;> cases b <;> decide

theorem pairedFactor_small (a b c d:Bool) :
    (pairedMarkedFactor a b c d).length≤9 ∧ ∀ m∈pairedMarkedFactor a b c d,m.2≤1 := by
  constructor
  · simp [pairedMarkedFactor,pairFactor]
  · intro m hm
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hm
    unfold pairMonomial markedMono
    have h (x y:Bool) (i:Fin 3): (markedMono x y i).2≤1:=by fin_cases i <;> cases x <;> cases y <;> decide
    exact Nat.mul_le_mul (h _ _ _) (h _ _ _)

theorem hitScoreTerm_small {b N:ℕ} (I:Finset (Fin N)) (k:ℕ) (c:ℚ):
    (hitScoreTerm (b:=b) I k c).SmallShape k := by
  exact ⟨Or.inl rfl,rfl,fun _=>hitFactor_small _ _⟩

theorem pairScoreTerm_small {b N:ℕ} (I:Finset (Fin N)) (k:ℕ) (c:ℚ) (i j:Fin b) (a z:Fin N):
    (pairScoreTerm I k c i j a z).SmallShape k := by
  exact ⟨Or.inl rfl,rfl,fun _=>hitFactor_small _ _⟩

theorem pairedScoreTerm_small {b N:ℕ} (I Ic J Jc:Finset (Fin N)) (k:ℕ) (c:ℚ):
    (pairedScoreTerm (b:=b) I Ic J Jc k c).SmallShape k := by
  exact ⟨Or.inr rfl,rfl,fun _=>pairedFactor_small _ _ _ _⟩

theorem scaleTerm_small {α:Type} (a:ℚ) {t:CoefficientTerm α} {k:ℕ}:
    (scaleTerm a t).SmallShape k↔t.SmallShape k := Iff.rfl

theorem penaltyTerms_small {b N C:ℕ} (k:ℕ) (I:Finset (Fin N)) (marks:Fin N→Finset (Fin C))
    (t:CoefficientTerm (ColumnToken b N)) (ht:t∈penaltyTerms k I marks) :
    t.SmallShape k := by
  unfold penaltyTerms at ht
  obtain ⟨L,hL,ht⟩:=List.mem_flatten.mp ht
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hL
  obtain ⟨L,hL,ht⟩:=List.mem_flatten.mp ht
  obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hL
  obtain ⟨L,hL,ht⟩:=List.mem_flatten.mp ht
  obtain ⟨a,rfl⟩:=List.mem_ofFn.mp hL
  obtain ⟨z,rfl⟩:=List.mem_ofFn.mp ht
  exact pairScoreTerm_small _ _ _ _ _ _ _

theorem Jterms_small {b N C R:ℕ} (g k:ℕ) (I:Fin R→Finset (Fin N))
    (marks:Fin R→Fin N→Finset (Fin C)) (t:CoefficientTerm (ColumnToken b N))
    (ht:t∈Jterms g k I marks) : t.SmallShape k := by
  unfold Jterms at ht
  obtain ⟨L,hL,ht⟩:=List.mem_flatten.mp ht
  obtain ⟨x,rfl⟩:=List.mem_ofFn.mp hL
  unfold JrowTerms at ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact hitScoreTerm_small _ _ _
  · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
    exact (scaleTerm_small _).mpr (penaltyTerms_small _ _ _ _ hu)

theorem Kterms_small {b N C R:ℕ} (k:ℕ) (I:Fin R→Finset (Fin N))
    (marks:Fin R→Fin N→Finset (Fin C)) (t:CoefficientTerm (ColumnToken b N))
    (ht:t∈Kterms k I marks) : t.SmallShape k := by
  unfold Kterms at ht
  obtain ⟨L,hL,ht⟩:=List.mem_flatten.mp ht
  obtain ⟨c,rfl⟩:=List.mem_ofFn.mp hL
  obtain ⟨L,hL,ht⟩:=List.mem_flatten.mp ht
  obtain ⟨x,rfl⟩:=List.mem_ofFn.mp hL
  obtain ⟨y,rfl⟩:=List.mem_ofFn.mp ht
  exact pairedScoreTerm_small _ _ _ _ _ _

theorem signedTerms_small {b N C R:ℕ} (g k:ℕ) (I:Fin R→Finset (Fin N))
    (marks:Fin R→Fin N→Finset (Fin C)) (t:CoefficientTerm (ColumnToken b N))
    (ht:t∈signedTerms b g k I marks) : t.SmallShape k := by
  unfold signedTerms at ht
  rcases List.mem_append.mp ht with ht|ht
  · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
    exact (scaleTerm_small _).mpr (Jterms_small _ _ _ _ _ hu)
  · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
    exact (scaleTerm_small _).mpr (Kterms_small _ _ _ _ hu)

theorem signedTerms_length {b N C R:ℕ} (g k:ℕ) (I:Fin R→Finset (Fin N))
    (marks:Fin R→Fin N→Finset (Fin C)) :
    (signedTerms b g k I marks).length=R*(1+b*b*N*N)+C*R*R := by
  simp [signedTerms,scaleTerms,Jterms_length,Kterms_length]

theorem CoefficientTerm.smallTable {α:Type} {t:CoefficientTerm α} {k:ℕ} (h:t.SmallShape k)
    (fs:List Factor) : (coefficientDP t.caps fs).length≤4*(k+1)^2 := by
  rw [coefficientDP_length,degrees_length]
  rcases h.1 with h|h <;> rw [h] <;> simp <;> nlinarith

end SharpSparseBases.Algorithm
