module
public import SharpSparseBases.AlgorithmTermShape
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm

def CoefficientTerm.ExponentShape {α:Type} (t:CoefficientTerm α) : Prop :=
  ∀a,∀ m∈t.factors a,m.1.length=t.caps.length ∧ ∀ e∈m.1,e≤1

theorem hitFactor_exponents (a b:Bool) :
    ∀ m∈hitFactor a b,m.1.length=2 ∧ ∀ e∈m.1,e≤1 := by
  intro m hm
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hm
  fin_cases i <;> cases a <;> cases b <;> simp [hitTerm]

theorem markedMono_exponents (a b:Bool) (i:Fin 3):
    (markedMono a b i).1.length=2 ∧ ∀ e∈(markedMono a b i).1,e≤1 := by
  fin_cases i <;> cases a <;> cases b <;> simp [markedMono,markedTerm]

theorem pairedFactor_exponents (a b c d:Bool):
    ∀m∈pairedMarkedFactor a b c d,m.1.length=4 ∧ ∀ e∈m.1,e≤1 := by
  intro m hm
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hm
  obtain ⟨hl,he⟩:=markedMono_exponents a b (finProdFinEquiv.symm i).1
  obtain ⟨hl',he'⟩:=markedMono_exponents c d (finProdFinEquiv.symm i).2
  unfold pairMonomial
  refine ⟨by simp [hl,hl'],?_⟩
  intro e h
  rcases List.mem_append.mp h with h|h
  · exact he e h
  · exact he' e h

theorem hitScoreTerm_exponents {b N:ℕ} (I:Finset (Fin N)) (k:ℕ) (c:ℚ):
    (hitScoreTerm (b:=b) I k c).ExponentShape := by
  exact fun _=>hitFactor_exponents _ _

theorem pairScoreTerm_exponents {b N:ℕ} (I:Finset (Fin N)) (k:ℕ) (c:ℚ) (i j:Fin b) (a z:Fin N):
    (pairScoreTerm I k c i j a z).ExponentShape := by
  exact fun _=>hitFactor_exponents _ _

theorem pairedScoreTerm_exponents {b N:ℕ} (I Ic J Jc:Finset (Fin N)) (k:ℕ) (c:ℚ):
    (pairedScoreTerm (b:=b) I Ic J Jc k c).ExponentShape := by
  exact fun _=>pairedFactor_exponents _ _ _ _

theorem scaleTerm_exponents {α:Type} (a:ℚ) {t:CoefficientTerm α}:
    (scaleTerm a t).ExponentShape↔t.ExponentShape := Iff.rfl

theorem penaltyTerms_exponents {b N C:ℕ} (k:ℕ) (I:Finset (Fin N)) (marks:Fin N→Finset (Fin C))
    (t:CoefficientTerm (ColumnToken b N)) (ht:t∈penaltyTerms k I marks) :
    t.ExponentShape := by
  unfold penaltyTerms at ht
  obtain ⟨L,hL,ht⟩:=List.mem_flatten.mp ht
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hL
  obtain ⟨L,hL,ht⟩:=List.mem_flatten.mp ht
  obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hL
  obtain ⟨L,hL,ht⟩:=List.mem_flatten.mp ht
  obtain ⟨a,rfl⟩:=List.mem_ofFn.mp hL
  obtain ⟨z,rfl⟩:=List.mem_ofFn.mp ht
  exact pairScoreTerm_exponents _ _ _ _ _ _ _

theorem Jterms_exponents {b N C R:ℕ} (g k:ℕ) (I:Fin R→Finset (Fin N))
    (marks:Fin R→Fin N→Finset (Fin C)) (t:CoefficientTerm (ColumnToken b N))
    (ht:t∈Jterms g k I marks) : t.ExponentShape := by
  unfold Jterms at ht
  obtain ⟨L,hL,ht⟩:=List.mem_flatten.mp ht
  obtain ⟨x,rfl⟩:=List.mem_ofFn.mp hL
  unfold JrowTerms at ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact hitScoreTerm_exponents _ _ _
  · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
    exact (scaleTerm_exponents _).mpr (penaltyTerms_exponents _ _ _ _ hu)

theorem Kterms_exponents {b N C R:ℕ} (k:ℕ) (I:Fin R→Finset (Fin N))
    (marks:Fin R→Fin N→Finset (Fin C)) (t:CoefficientTerm (ColumnToken b N))
    (ht:t∈Kterms k I marks) : t.ExponentShape := by
  unfold Kterms at ht
  obtain ⟨L,hL,ht⟩:=List.mem_flatten.mp ht
  obtain ⟨c,rfl⟩:=List.mem_ofFn.mp hL
  obtain ⟨L,hL,ht⟩:=List.mem_flatten.mp ht
  obtain ⟨x,rfl⟩:=List.mem_ofFn.mp hL
  obtain ⟨y,rfl⟩:=List.mem_ofFn.mp ht
  exact pairedScoreTerm_exponents _ _ _ _ _ _

theorem signedTerms_exponents {b N C R:ℕ} (g k:ℕ) (I:Fin R→Finset (Fin N))
    (marks:Fin R→Fin N→Finset (Fin C)) (t:CoefficientTerm (ColumnToken b N))
    (ht:t∈signedTerms b g k I marks) : t.ExponentShape := by
  unfold signedTerms at ht
  rcases List.mem_append.mp ht with ht|ht
  · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
    exact (scaleTerm_exponents _).mpr (Jterms_exponents _ _ _ _ _ hu)
  · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
    exact (scaleTerm_exponents _).mpr (Kterms_exponents _ _ _ _ hu)

theorem aggregate_exponents {α:Type} (t:CoefficientTerm α) (h:t.ExponentShape)
    (pre:List α) (supports:List (List α)) (p:Factor) (hp:p∈aggregate (sampleOf t.factors pre supports)):
    ∀ m∈p,m.1.length=t.caps.length ∧ ∀ e∈m.1,e≤1 := by
  unfold aggregate sampleOf at hp
  rw [List.map_append] at hp
  rcases List.mem_append.mp hp with hp|hp
  · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hp
    obtain ⟨a,_,rfl⟩:=List.mem_map.mp hu
    simpa using h a
  · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hp
    obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hu
    intro m hm
    obtain ⟨q,hq,hm⟩:=List.mem_flatten.mp hm
    obtain ⟨a,_,rfl⟩:=List.mem_map.mp hq
    exact h a m hm

theorem scoreJob_exponent_fits {α:Type} (t:CoefficientTerm α) (k bits:ℕ)
    (h:t.SmallShape k) (he:t.ExponentShape)
    (hk:k<2^bits) (hb:1<2^bits)
    (pre:List α) (supports:List (List α)) :
    (∀ x∈t.caps,x<2^bits) ∧ BoundedDegree t.caps t.query ∧
    (∀ p∈aggregate (sampleOf t.factors pre supports),∀ m∈p,
      m.1.length=t.caps.length ∧ ∀e∈m.1,e<2^bits) := by
  refine ⟨?_,t.bounded,?_⟩
  · rcases h.1 with hc|hc <;> rw [hc] <;> simp [hk,hb,show 0<2^bits by positivity]
  · intro p hp m hm
    have hx:=aggregate_exponents t he pre supports p hp m hm
    exact ⟨hx.1,fun e he=>(hx.2 e he).trans_lt hb⟩

theorem signedScoreJob_exponent_fits {R C N b:ℕ} (g k bits:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (hk:k<2^bits) (hb:1<2^bits)
    (t:CoefficientTerm (ColumnToken b N)) (ht:t∈signedTerms b g k I marks)
    (pre:List (ColumnToken b N)) (supports:List (List (ColumnToken b N))) :
    (∀ x∈t.caps,x<2^bits) ∧ BoundedDegree t.caps t.query ∧
    (∀ p∈aggregate (sampleOf t.factors pre supports),∀ m∈p,
      m.1.length=t.caps.length ∧ ∀e∈m.1,e<2^bits) :=
  scoreJob_exponent_fits t k bits (signedTerms_small g k I marks t ht)
    (signedTerms_exponents g k I marks t ht) hk hb pre supports

end SharpSparseBases.Algorithm
