module
public import SharpSparseBases.WitnessDiagonalPatterns
public import SharpSparseBases.UnweightedDiagonalScalar
import all SharpSparseBases.WitnessProbability
import all SharpSparseBases.WitnessGreedy

@[expose] public section
namespace SharpSparseBases
open WeightedMarked
universe u
variable {A X Last : Type u} [DecidableEq A] {d b k : ℕ} {Z : Fin d→Type u}

/-- Exact same-row overlaps: injectivity in a forbids every cross-label full pair. -/
theorem overlapG_same_row [Fintype (Tuple Z)] [Nonempty (Tuple Z)]
    (T : SolvedTable X A Z Last) (x : X) (a c : A) :
    overlapG T x x a c = if a=c then 1 else 0 := by
  classical
  unfold overlapG
  by_cases h:a=c
  · subst c; simp [uniformProb,uniformMean_const]
  · have he : (fun z=>T.F x a z=T.F x c z) = fun _=>False :=
      funext fun z => propext (iff_false_intro (fun hz=>h (T.injective_target x z hz)))
    rw [he]; simp [uniformProb,uniformMean_const,h]

/-- When full-pair endpoints share labels, the full pair product is N^j;
any genuine mismatched pair gives zero. -/
theorem diagonal_full_weight {U V : Finset A} (M : Finset (↥U×↥V))
    [Fintype (Tuple Z)] [Nonempty (Tuple Z)] [Fintype Last]
    (T : SolvedTable X A Z Last) (x : X)
    (hM : ∀ p∈M,p.1.val=p.2.val) :
    (∏ p∈M,(Fintype.card Last:ℝ)*overlapG T x x p.1.val p.2.val) =
      (Fintype.card Last:ℝ)^M.card := by
  classical
  have he : (∏ p∈M,(Fintype.card Last:ℝ)*overlapG T x x p.1.val p.2.val) =
      ∏ _p∈M,(Fintype.card Last:ℝ) := by
    apply Finset.prod_congr rfl
    intro p hp
    simp [overlapG_same_row,hM p hp]
  rw [he,Finset.prod_const]

theorem diagonal_full_weight_zero {U V : Finset A} (M : Finset (↥U×↥V))
    [Fintype (Tuple Z)] [Nonempty (Tuple Z)] [Fintype Last]
    (T : SolvedTable X A Z Last) (x : X)
    (hM : ∃ p∈M,p.1.val≠p.2.val) :
    (∏ p∈M,(Fintype.card Last:ℝ)*overlapG T x x p.1.val p.2.val)=0 := by
  obtain ⟨p,hp,hne⟩ := hM
  apply Finset.prod_eq_zero hp
  simp [overlapG_same_row,hne]

/-- A diagonal full matching is exactly the set of shared labels; injectivity
ensures there is one actual pair per label. -/
def diagonalLabels {U V : Finset A} (M : Finset (↥U×↥V)) : Finset A :=
  M.image (fun p=>p.1.val)

theorem diagonalLabels_subset {U V : Finset A} (M : Finset (↥U×↥V))
    (hM : ∀ p∈M,p.1.val=p.2.val) : diagonalLabels M⊆U∩V := by
  intro a ha
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
  exact Finset.mem_inter.mpr ⟨p.1.property,(hM p hp).symm ▸ p.2.property⟩

theorem diagonalLabels_card {U V : Finset A} (M : Finset (↥U×↥V))
    (hM : ∀ p∈M,p.1.val=p.2.val) :
    (diagonalLabels M).card=M.card := by
  unfold diagonalLabels
  apply Finset.card_image_of_injOn
  intro p hp q hq h
  exact Prod.ext (Subtype.ext h) (Subtype.ext ((hM p hp).symm.trans (h.trans (hM q hq))))

theorem diagonalLabels_injective {U V : Finset A} {M M' : Finset (↥U×↥V)}
    (hM : ∀ p∈M,p.1.val=p.2.val) (hM' : ∀ p∈M',p.1.val=p.2.val)
    (h : diagonalLabels M=diagonalLabels M') : M=M' := by
  ext p
  constructor
  · intro hp
    have hh : p.1.val∈diagonalLabels M' := h ▸ Finset.mem_image.mpr ⟨p,hp,rfl⟩
    obtain ⟨q,hq,hqp⟩ := Finset.mem_image.mp hh
    have he : q=p := Prod.ext (Subtype.ext hqp) (Subtype.ext ((hM' q hq).symm.trans (hqp.trans (hM p hp))))
    exact he ▸ hq
  · intro hp
    have hh : p.1.val∈diagonalLabels M := h.symm ▸ Finset.mem_image.mpr ⟨p,hp,rfl⟩
    obtain ⟨q,hq,hqp⟩ := Finset.mem_image.mp hh
    have he : q=p := Prod.ext (Subtype.ext hqp) (Subtype.ext ((hM q hq).symm.trans (hqp.trans (hM' p hp))))
    exact he ▸ hq

/-- Scalar exact absolute-pattern bound after factoring out the first witness's
success probability: each additional test pays b^n/N, each residual edge L/b. -/
theorem diagonal_pattern_scalar (b n k m e : ℕ) (hm : m≤k) (he : e≤n*(k-m))
    (hb : 0<b) (N L : ℝ) (hN : 0<N) :
    (b:ℝ)^(n*k-(n*m+e)) * L^e * N^m / N^k =
      ((b:ℝ)^n/N)^(k-m) * (L/b)^e := by
  have hb' : (b:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hb
  have hk : k-m+m=k := Nat.sub_add_cancel hm
  have hmul : n*(k-m)+n*m=n*k := by rw [←Nat.mul_add,hk]
  have hex : n*k-(n*m+e) = n*(k-m)-e := by omega
  rw [hex,div_pow,div_pow,←pow_mul]
  have he' : n*(k-m)-e+e=n*(k-m) := Nat.sub_add_cancel he
  -- Use exact powers rather than approximating the factorial count.
  have hpow : (b:ℝ)^(n*(k-m)) = (b:ℝ)^(n*(k-m)-e)*(b:ℝ)^e := by rw [←pow_add,he']
  have hNpow : N^k=N^(k-m)*N^m := by rw [←pow_add,hk]
  rw [hpow,hNpow]
  field_simp [hb',hN.ne']

end SharpSparseBases
