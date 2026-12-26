module
public import SharpSparseBases.UnweightedColoredEdges
public import SharpSparseBases.WitnessMatchingEnumeration
public import SharpSparseBases.WitnessRetention
import all SharpSparseBases.WitnessGreedy
import all SharpSparseBases.WitnessProbability

/-! # Average exact position coincidences before averaging symbols -/
@[expose] public section
namespace SharpSparseBases
open WeightedMarked
universe u v
variable {U : Type u} {V : Type v} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
variable {n b k : ℕ}

def nonFullEdges (E : Finset (Fin n × (U×V))) : Finset (Fin n × (U×V)) :=
  E \ (Finset.univ.product (allFullPairs E))

theorem fullEdges_subset (E : Finset (Fin n × (U×V))) :
    Finset.univ.product (allFullPairs E) ⊆ E := by
  intro p hp
  exact ((Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2) p.1

theorem pattern_reconstruct (E : Finset (Fin n × (U×V))) :
    Finset.univ.product (allFullPairs E) ∪ nonFullEdges E = E :=
  Finset.union_sdiff_of_subset (fullEdges_subset E)

theorem pattern_card (E : Finset (Fin n × (U×V))) :
    n*(allFullPairs E).card+(nonFullEdges E).card=E.card := by
  unfold nonFullEdges
  rw [Finset.card_sdiff_of_subset (fullEdges_subset E)]
  change n*(allFullPairs E).card + (E.card-((Finset.univ : Finset (Fin n)) ×ˢ allFullPairs E).card) = E.card
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
  have h := Finset.card_le_card (fullEdges_subset E)
  change ((Finset.univ : Finset (Fin n)) ×ˢ allFullPairs E).card ≤ E.card at h
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin] at h
  omega

theorem nonFullEdges_one (E : Finset (Fin 1 × (U×V))) : nonFullEdges E=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨he,hno⟩ := Finset.mem_sdiff.mp he
  apply hno
  refine Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  intro i
  rw [Subsingleton.elim i e.1]
  exact he

theorem allFullPairs_isMatching (hn : 0<n) (f : Fin n→(U ↪ Fin b)) (g : Fin n→(V ↪ Fin b)) :
    isMatching (allFullPairs (coloredOverlap f g)) := by
  let i : Fin n := ⟨0,hn⟩
  have hsub : allFullPairs (coloredOverlap f g) ⊆ axisOverlap (f i) (g i) := by
    intro p hp
    have h := (Finset.mem_filter.mp hp).2 i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
  have h := axisOverlap_isMatching (f i) (g i)
  exact ⟨fun p hp q hq he => h.1 p (hsub hp) q (hsub hq) he,
    fun p hp q hq he => h.2 p (hsub hp) q (hsub hq) he⟩

/-- A finite expectation is exactly the sum over actual pattern fibres. -/
theorem uniformMean_pattern {Ω : Type*} {P : Type*} [Fintype Ω] [DecidableEq P]
    (pat : Ω→P) (F : P→ℝ) :
    uniformMean (fun ω => F (pat ω)) =
      ∑ p∈Finset.univ.image pat, uniformProb (fun ω => pat ω=p)*F p := by
  classical
  let S := Finset.univ.image pat
  have he (ω : Ω) : F (pat ω) =
      ∑ p∈S, F p*(if pat ω=p then 1 else 0) := by
    rw [Finset.sum_eq_single (pat ω)]
    · simp
    · intro p _ hp
      simp [hp.symm]
    · intro h; exact (h (Finset.mem_image.mpr ⟨ω,Finset.mem_univ _,rfl⟩)).elim
  simp only [he,uniformMean_sum_finset,uniformMean_mul_const]
  apply Finset.sum_congr rfl
  intro p _
  unfold uniformProb
  rw [mul_comm]
  congr 1
  unfold uniformMean
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : pat ω=p <;> simp [h]

/-- The exact position-averaging lemma: only after weighting each exact
realized pattern by its injection probability do we discard compatibility of
residual colored edges. The n=1 case has no residual factor. -/
theorem position_average_bound (hn : 0<n) (hU : Fintype.card U=k) (hV : Fintype.card V=k)
    (hkb : k≤b) (f : Fin n→(U ↪ Fin b)) (L : ℝ) (hL : 0≤L)
    (w : U×V→ℝ) (hw : ∀ p,0≤w p) :
    uniformMean (fun g : Fin n→(V ↪ Fin b) =>
      L^(nonFullEdges (coloredOverlap f g)).card *
      ∏ p∈allFullPairs (coloredOverlap f g),w p) ≤
      (if n=1 then 1 else (1+L/((b-k+1:ℕ):ℝ))^(n*k*k)) *
        matchingPolynomial (fun p => w p/((b-k+1:ℕ):ℝ)^n) := by
  classical
  let B := ((b-k+1:ℕ):ℝ)
  let W (M : Finset (U×V)) := ∏ p∈M,w p/B^n
  let patterns := (Finset.univ : Finset (Fin n→(V ↪ Fin b))).image (coloredOverlap f)
  let residues : Finset (Finset (Fin n×(U×V))) :=
    if n=1 then {∅} else (Finset.univ : Finset (Fin n×(U×V))).powerset
  have hB : 0<B := by dsimp [B]; positivity
  have hW (M : Finset (U×V)) : 0≤W M := Finset.prod_nonneg fun p _=>div_nonneg (hw p) (pow_nonneg hB.le _)
  have hM (E : Finset (Fin n×(U×V))) (hE : E∈patterns) : allFullPairs E∈matchingFamily := by
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hE
    exact (matchingFamily_mem _).mpr (allFullPairs_isMatching hn f g)
  have hR (E : Finset (Fin n×(U×V))) : nonFullEdges E∈residues := by
    by_cases h:n=1
    · subst n; simp [residues,nonFullEdges_one]
    · simp [residues,h]
  have hterm (E : Finset (Fin n×(U×V))) :
      uniformProb (fun g : Fin n→(V ↪ Fin b) => coloredOverlap f g=E) *
          (L^(nonFullEdges E).card*∏ p∈allFullPairs E,w p) ≤
      (L/B)^(nonFullEdges E).card*W (allFullPairs E) := by
    have hh := coloredOverlap_exact_prob_le hU hV hkb f E
    have hF : 0≤L^(nonFullEdges E).card*∏ p∈allFullPairs E,w p :=
      mul_nonneg (pow_nonneg hL _) (Finset.prod_nonneg (fun p _=>hw p))
    calc
      _ ≤ (1/B^E.card)*(L^(nonFullEdges E).card*∏ p∈allFullPairs E,w p) :=
        mul_le_mul_of_nonneg_right hh hF
      _ = _ := by
        unfold W
        rw [Finset.prod_div_distrib,Finset.prod_const,←pow_mul,←pattern_card E,pow_add,div_pow]
        field_simp [hB.ne']
  rw [uniformMean_pattern (coloredOverlap f) (fun E => L^(nonFullEdges E).card*∏ p∈allFullPairs E,w p)]
  change (∑ E∈patterns,_) ≤ _
  apply (Finset.sum_le_sum (fun E _ => hterm E)).trans
  have ht : (∑ E∈patterns,(L/B)^(nonFullEdges E).card*W (allFullPairs E)) ≤
      ∑ p∈matchingFamily ×ˢ residues, (L/B)^p.2.card*W p.1 := by
    apply Finset.sum_le_sum_of_injOn (fun E => (allFullPairs E,nonFullEdges E))
    · intro E hE E' hE' he
      have h1 : allFullPairs E=allFullPairs E' := congrArg Prod.fst he
      have h2 : nonFullEdges E=nonFullEdges E' := congrArg Prod.snd he
      rw [←pattern_reconstruct E,←pattern_reconstruct E',h1,h2]
    · intro p hp
      obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨hM E hE,hR E⟩
    · intro E _; exact le_rfl
    · intro p _ _
      exact mul_nonneg (pow_nonneg (div_nonneg hL hB.le) _) (hW p.1)
  apply ht.trans
  rw [Finset.sum_product]
  have hsum : (∑ p∈residues,(L/B)^p.card) =
      if n=1 then 1 else (1+L/B)^(n*k*k) := by
    by_cases h:n=1
    · simp [residues,h]
    · simp only [residues,h,ite_false]
      have he : (∑ p∈(Finset.univ : Finset (Fin n×(U×V))).powerset,(L/B)^p.card) =
          ∑ p∈(Finset.univ : Finset (Fin n×(U×V))).powerset,∏ _e∈p,L/B := by simp [div_pow]
      rw [he,←Finset.prod_one_add]
      simp [Fintype.card_prod,hU,hV,Nat.mul_assoc]
  apply le_of_eq
  calc
    _ = ∑ M∈matchingFamily, (∑ p∈residues,(L/B)^p.card)*W M := by simp [Finset.sum_mul]
    _ = (if n=1 then 1 else (1+L/B)^(n*k*k))*matchingPolynomial (fun p => w p/B^n) := by
      rw [hsum]
      unfold matchingPolynomial W
      rw [Finset.mul_sum]

end SharpSparseBases
