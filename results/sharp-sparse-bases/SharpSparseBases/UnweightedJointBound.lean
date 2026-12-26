module
public import SharpSparseBases.UnweightedFullMatching
import all SharpSparseBases.WitnessProbability
import all SharpSparseBases.WitnessGreedy

/-! # Joint witness probability: exact full matching and non-full edge loss -/
@[expose] public section
namespace SharpSparseBases
universe u
variable {X A Last : Type u} {d b k : ℕ} {Z : Fin d→Type u} [DecidableEq A]
variable [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] [Fintype Last] [Nonempty Last] [DecidableEq Last]
variable (w₁ w₂ : UnweightedWitness A d b k)
variable (T : SolvedTable X A Z Last) (x y : X)

noncomputable def pairFullWeight (p : TestLeft w₁ × TestLeft w₂) : ℝ :=
  (Fintype.card Last:ℝ)*overlapG T x y p.1.val p.2.val

noncomputable def pairSuccessProb (C : Finset (PairTest w₁ w₂)) : ℝ :=
  uniformProb (fun draw => ∀ t∈C,pairTestSuccess w₁ w₂ T x y t draw)

omit [DecidableEq Last] in
theorem pairSuccessProb_nonneg (C : Finset (PairTest w₁ w₂)) :
    0≤pairSuccessProb w₁ w₂ T x y C := by
  classical
  unfold pairSuccessProb
  rw [uniformProb_eq_card]
  positivity

omit [DecidableEq Last] in
theorem pairSuccessProb_union (A' B' : Finset (PairTest w₁ w₂))
    (hS : Disjoint (usedSlots (pairTestSlots w₁ w₂) A') (usedSlots (pairTestSlots w₁ w₂) B')) :
    pairSuccessProb w₁ w₂ T x y (A'∪B') =
      pairSuccessProb w₁ w₂ T x y A' * pairSuccessProb w₁ w₂ T x y B' := by
  classical
  unfold pairSuccessProb
  have he : (fun draw => ∀ t∈A'∪B',pairTestSuccess w₁ w₂ T x y t draw) =
      fun draw => (∀ t∈A',pairTestSuccess w₁ w₂ T x y t draw) ∧
        (∀ t∈B',pairTestSuccess w₁ w₂ T x y t draw) := by
    funext draw
    apply propext
    simp only [Finset.mem_union]
    constructor
    · intro h; exact ⟨fun t ht => h t (Or.inl ht),fun t ht => h t (Or.inr ht)⟩
    · rintro ⟨hA,hB⟩ t (ht|ht)
      · exact hA t ht
      · exact hB t ht
  rw [he]
  apply uniformProb_independent_slots (usedSlots (pairTestSlots w₁ w₂) A')
  · intro a c hac
    constructor <;> intro h t ht
    · exact (pairTest_depends w₁ w₂ T x y t a c (fun i hi => hac i (Finset.mem_biUnion.mpr ⟨t,ht,hi⟩))).mp (h t ht)
    · exact (pairTest_depends w₁ w₂ T x y t a c (fun i hi => hac i (Finset.mem_biUnion.mpr ⟨t,ht,hi⟩))).mpr (h t ht)
  · intro a c hac
    constructor <;> intro h t ht
    · exact (pairTest_depends w₁ w₂ T x y t a c (fun i hi => hac i (fun hh =>
        Finset.disjoint_left.mp hS hh (Finset.mem_biUnion.mpr ⟨t,ht,hi⟩)))).mp (h t ht)
    · exact (pairTest_depends w₁ w₂ T x y t a c (fun i hi => hac i (fun hh =>
        Finset.disjoint_left.mp hS hh (Finset.mem_biUnion.mpr ⟨t,ht,hi⟩)))).mpr (h t ht)

/-- Exact source component bound for any actual finite set of tests, normalized
by N^{-v}; full matching contributions and the remaining coloured edge count
are literal objects computed from the injections. -/
theorem pairJoint_component_bound (C : Finset (PairTest w₁ w₂)) (Q : ℝ) (hQ : 1≤Q)
    (hsize : ∀ i,1/(Fintype.card (Z i):ℝ)≤Q/(Fintype.card Last:ℝ)) :
    (d+1)*(fullPairMatching w₁ w₂ C).card ≤ (sharedSlots (pairTestSlots w₁ w₂) C).card ∧
    pairSuccessProb w₁ w₂ T x y C*(Fintype.card Last:ℝ)^C.card ≤
      (Q^2*(Fintype.card Last:ℝ)^(1/(2*((d+1):ℝ))))^
        ((sharedSlots (pairTestSlots w₁ w₂) C).card-(d+1)*(fullPairMatching w₁ w₂ C).card) *
          ∏ p ∈ fullPairMatching w₁ w₂ C, pairFullWeight w₁ w₂ T x y p := by
  classical
  obtain ⟨cs,hcs⟩ := slotPartition_exists (pairTestSlots w₁ w₂) C
  let N := (Fintype.card Last:ℝ)
  let L := Q^2*N^(1/(2*((d+1):ℝ)))
  have hN : 0<N := by dsimp [N]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card Last)
  have hL : 0≤L := by dsimp [L]; positivity
  have hw (p : TestLeft w₁ × TestLeft w₂) : 0≤pairFullWeight w₁ w₂ T x y p :=
    mul_nonneg hN.le (overlapG_nonneg T x y _ _)
  induction hcs with
  | empty =>
    have hf : fullPairMatching w₁ w₂ (∅:Finset (PairTest w₁ w₂)) = ∅ := by
      ext p; simp [fullPairMatching_mem]
    have he : sharedSlots (pairTestSlots w₁ w₂) (∅:Finset (PairTest w₁ w₂)) = ∅ := by
      ext i; simp [sharedSlots,slotEndpoints]
    rw [hf,he]
    have hP : pairSuccessProb w₁ w₂ T x y (∅:Finset (PairTest w₁ w₂)) = 1 := by
      unfold pairSuccessProb
      have he' : (fun draw => ∀ t∈(∅:Finset (PairTest w₁ w₂)),pairTestSuccess w₁ w₂ T x y t draw) = fun _=>True := by
        funext draw; simp
      rw [he']; simp [uniformProb,uniformMean_const]
    simp [hP]
  | @leaf C hnon hConn =>
    have hpos := Finset.card_pos.mpr hnon
    by_cases hsingle : C.card=1
    · obtain ⟨t,rfl⟩ := Finset.card_eq_one.mp hsingle
      have hf : fullPairMatching w₁ w₂ ({t}:Finset (PairTest w₁ w₂))=∅ := by
        apply fullPairMatching_empty_of_nofull
        intro a ha c hc hne
        have h : a=c := (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hc).symm
        exact (hne h).elim
      have hp : pairSuccessProb w₁ w₂ T x y {t} = 1/N := by
        unfold pairSuccessProb
        have he : (fun draw => ∀ q∈({t}:Finset (PairTest w₁ w₂)),pairTestSuccess w₁ w₂ T x y q draw) =
            pairTestSuccess w₁ w₂ T x y t := by funext draw; simp
        rw [he]
        exact pairTest_single_probability w₁ w₂ T x y t
      rw [hf,sharedSlots_singleton,hp]
      simp [N,hN.ne']
    · have htwo : 2≤C.card := by omega
      by_cases hfull : ∃ t∈C,∃ q∈C,t≠q ∧ FullTestPair w₁ w₂ t q
      · obtain ⟨t,ht,q,hq,hne,hfull⟩ := hfull
        obtain ⟨a,c,hpair,hfull'⟩ := fullPair_orient w₁ w₂ hne hfull
        have he := (fullPair_is_component w₁ w₂ C hConn t q ht hq hne hfull).trans hpair
        subst C
        have hf := fullPairMatching_singleton_pair w₁ w₂ a c hfull'
        rw [hf,sharedSlots_fullPair w₁ w₂ a c hfull',pairTestSlots_card]
        have hP : pairSuccessProb w₁ w₂ T x y {Sum.inl a,Sum.inr c} =
            overlapG T x y a.val c.val/N := by
          unfold pairSuccessProb
          have he : (fun draw => ∀ t∈({Sum.inl a,Sum.inr c}:Finset (PairTest w₁ w₂)),
            pairTestSuccess w₁ w₂ T x y t draw) = fun draw =>
            pairTestSuccess w₁ w₂ T x y (.inl a) draw ∧ pairTestSuccess w₁ w₂ T x y (.inr c) draw := by
            funext draw
            apply propext
            simp only [Finset.mem_insert,Finset.mem_singleton]
            constructor
            · intro h; exact ⟨h _ (Or.inl rfl),h _ (Or.inr rfl)⟩
            · rintro ⟨hA,hB⟩ t (h|h)
              · exact h.symm ▸ hA
              · exact h.symm ▸ hB
          rw [he]
          exact fullTestPair_probability w₁ w₂ T x y (.inl a) (.inr c) hfull'
        rw [hP]
        simp only [Finset.card_singleton,mul_one,Nat.sub_self,pow_zero,Finset.prod_singleton,
          Finset.card_insert_of_notMem (show Sum.inl a ∉ ({Sum.inr c}:Finset (PairTest w₁ w₂)) by simp),
          pairFullWeight]
        refine ⟨le_rfl,?_⟩
        rw [one_mul]
        change overlapG T x y a.val c.val / N * N^(1+1) ≤ N * overlapG T x y a.val c.val
        norm_num
        field_simp [hN.ne']
        exact le_rfl
      · push Not at hfull
        have hf := fullPairMatching_empty_of_nofull w₁ w₂ C hfull
        rw [hf]
        simp only [Finset.card_empty,mul_zero,Nat.sub_zero,Finset.prod_empty,mul_one]
        refine ⟨Nat.zero_le _,?_⟩
        exact pairComponent_nonfull_normalized w₁ w₂ T x y C hConn htwo hfull Q hQ hsize
  | @split A' B' L' R' hAB hS hA hB ihA ihB =>
    have he := fullPairMatching_union w₁ w₂ A' B' hS
    have hd := fullPairMatching_disjoint w₁ w₂ A' B' hAB
    have hse := sharedSlots_union (pairTestSlots w₁ w₂) A' B' hS
    have hsd := hS.mono (sharedSlots_subset_used _ _) (sharedSlots_subset_used _ _)
    rw [he,hse,Finset.card_union_of_disjoint hd,Finset.card_union_of_disjoint hsd,
      pairSuccessProb_union w₁ w₂ T x y A' B' hS,Finset.card_union_of_disjoint hAB,
      Finset.prod_union hd,pow_add]
    have hca := ihA.1
    have hcb := ihB.1
    constructor
    · rw [Nat.mul_add]; omega
    · have hExpo : (sharedSlots (pairTestSlots w₁ w₂) A').card +
          (sharedSlots (pairTestSlots w₁ w₂) B').card - (d+1)*
          ((fullPairMatching w₁ w₂ A').card+(fullPairMatching w₁ w₂ B').card) =
          ((sharedSlots (pairTestSlots w₁ w₂) A').card-(d+1)*(fullPairMatching w₁ w₂ A').card) +
          ((sharedSlots (pairTestSlots w₁ w₂) B').card-(d+1)*(fullPairMatching w₁ w₂ B').card) := by
        rw [Nat.mul_add]; omega
      rw [hExpo,pow_add]
      have ha := ihA.2
      have hb := ihB.2
      have hprobA := pairSuccessProb_nonneg w₁ w₂ T x y A'
      have hprobB := pairSuccessProb_nonneg w₁ w₂ T x y B'
      have hWA : 0≤∏ p∈fullPairMatching w₁ w₂ A',pairFullWeight w₁ w₂ T x y p :=
        Finset.prod_nonneg (fun p _ => hw p)
      have hh := mul_le_mul ha hb (mul_nonneg hprobB (pow_nonneg hN.le _)) (mul_nonneg (pow_nonneg hL _) hWA)
      convert hh using 1 <;> ring

omit [DecidableEq A] [∀ i,Nonempty (Z i)] [Nonempty Last] [DecidableEq Last] in
/-- The all-test probability is precisely the two actual sample witness events. -/
theorem pairSuccessProb_univ :
    pairSuccessProb w₁ w₂ T x y Finset.univ =
      uniformProb (fun s => witnessSuccess T x w₁ s ∧ witnessSuccess T y w₂ s) := by
  classical
  unfold pairSuccessProb
  rw [uniformProb_equiv assignmentEquiv]
  congr 1
  funext s
  apply propext
  constructor
  · intro h
    exact ⟨fun a => h (.inl a) (Finset.mem_univ _),fun a => h (.inr a) (Finset.mem_univ _)⟩
  · rintro ⟨h₁,h₂⟩ t _
    cases t with
    | inl a => exact h₁ a
    | inr a => exact h₂ a

/-- Actual witnessed joint normalized probability, in the literal form required
before averaging the positions and subsequently the symbol sets. -/
theorem joint_witness_component_bound (Q : ℝ) (hQ : 1≤Q)
    (hsize : ∀ i,1/(Fintype.card (Z i):ℝ)≤Q/(Fintype.card Last:ℝ)) :
    (d+1)*(fullPairMatching w₁ w₂ Finset.univ).card ≤
        (sharedSlots (pairTestSlots w₁ w₂) Finset.univ).card ∧
    uniformProb (fun s => witnessSuccess T x w₁ s ∧ witnessSuccess T y w₂ s) *
      (Fintype.card Last:ℝ)^(2*k) ≤
      (Q^2*(Fintype.card Last:ℝ)^(1/(2*((d+1):ℝ))))^
        ((sharedSlots (pairTestSlots w₁ w₂) Finset.univ).card-(d+1)*(fullPairMatching w₁ w₂ Finset.univ).card) *
        ∏ p∈fullPairMatching w₁ w₂ Finset.univ,pairFullWeight w₁ w₂ T x y p := by
  have h := pairJoint_component_bound w₁ w₂ T x y Finset.univ Q hQ hsize
  have hcard : (Finset.univ : Finset (PairTest w₁ w₂)).card = 2*k := by
    rw [Finset.card_univ,Fintype.card_sum,Fintype.card_coe,Fintype.card_coe,w₁.1.property,w₂.1.property]
    omega
  rw [pairSuccessProb_univ,hcard] at h
  exact h

end SharpSparseBases
