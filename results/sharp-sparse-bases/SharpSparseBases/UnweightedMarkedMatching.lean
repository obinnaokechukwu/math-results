module
public import SharpSparseBases.UnweightedMarkedInclusion
public import SharpSparseBases.WitnessMatchingEnumeration
public import SharpSparseBases.UnweightedMomentAssembly
public import SharpSparseBases.WitnessPrivateDraw
import all SharpSparseBases.WitnessProbability

/-! # Marked endpoint charge in the actual matching polynomial. -/
@[expose] public section
namespace SharpSparseBases
open WeightedMarked
universe u
variable {A : Type u} [Fintype A] [DecidableEq A]

/-- Endpoints of an actual matching on labeled copies of the ambient alphabet. -/
def leftEndpoints (M : Finset (A×A)) : Finset A := M.image Prod.fst
def rightEndpoints (M : Finset (A×A)) : Finset A := M.image Prod.snd

/-- The restricted matching sum injects into the ambient matching family with
both endpoint sets contained in the sampled sets. -/
theorem restricted_matching_le (U V : Finset A) (w : A×A→ℝ) (hw : ∀ e,0≤w e) :
    matchingPolynomial (fun p : ↥U×↥V=>w (p.1.val,p.2.val)) ≤
      ∑ M∈matchingFamily,if leftEndpoints M⊆U ∧ rightEndpoints M⊆V then
        ∏ e∈M,w e else 0 := by
  classical
  let emb : (↥U×↥V) ↪ A×A := ⟨fun p=>(p.1.val,p.2.val),by
    intro p q h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))⟩
  let f (M : Finset (↥U×↥V)) := M.map emb
  unfold matchingPolynomial
  apply Finset.sum_le_sum_of_injOn f
  · intro M _ M' _ h
    exact Finset.map_injective emb h
  · intro M hM
    obtain ⟨L,hL,he⟩ := Finset.mem_image.mp hM
    rw [←he]
    apply (matchingFamily_mem _).mpr
    have hm := (matchingFamily_mem L).mp hL
    constructor
    · intro p hp q hq he
      obtain ⟨p',hp',rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨q',hq',rfl⟩ := Finset.mem_map.mp hq
      exact congrArg emb (hm.1 p' hp' q' hq' (Subtype.ext he))
    · intro p hp q hq he
      obtain ⟨p',hp',rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨q',hq',rfl⟩ := Finset.mem_map.mp hq
      exact congrArg emb (hm.2 p' hp' q' hq' (Subtype.ext he))
  · intro M _
    have hL : leftEndpoints (f M)⊆U := by
      intro p hp
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp he
      exact v.1.property
    have hR : rightEndpoints (f M)⊆V := by
      intro p hp
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp he
      exact v.2.property
    rw [show (if leftEndpoints (f M)⊆U ∧ rightEndpoints (f M)⊆V then ∏ e∈f M,w e else 0)=∏ e∈f M,w e from by simp [hL,hR]]
    rw [show f M=M.map emb by rfl,Finset.prod_map]
    rfl
  · intro M _ _
    split
    · exact Finset.prod_nonneg fun e _=>hw e
    · exact le_rfl

/-- Marked-set averaging, keeping actual left/right endpoint events independent. -/
theorem marked_matching_average_le (a : A) {k : ℕ} (hk : 0<k)
    (hkr : k≤Fintype.card A) (hr : 2≤Fintype.card A)
    (w : A×A→ℝ) (hw : ∀ e,0≤w e) :
    uniformMean (fun U : MarkedSets a k => uniformMean (fun V : MarkedSets a k =>
      matchingPolynomial (fun p : ↥U.val×↥V.val=>w (p.1.val,p.2.val)))) ≤
    ∑ M∈matchingFamily,
      (((k-1:ℕ):ℝ)/((Fintype.card A-1:ℕ):ℝ))^((leftEndpoints M).erase a).card *
      (((k-1:ℕ):ℝ)/((Fintype.card A-1:ℕ):ℝ))^((rightEndpoints M).erase a).card *
      ∏ e∈M,w e := by
  classical
  let Ω := MarkedSets a k
  let P (M : Finset (A×A)) := ∏ e∈M,w e
  let E (M : Finset (A×A)) (U : Ω) := leftEndpoints M⊆U.val
  let F (M : Finset (A×A)) (V : Ω) := rightEndpoints M⊆V.val
  have hpoint (U V : Ω) := restricted_matching_le U.val V.val w hw
  have h := uniformMean_mono (fun U : Ω => uniformMean_mono (hpoint U))
  apply h.trans
  have hs (U V : Ω) :
      (∑ M∈matchingFamily, if E M U ∧ F M V then P M else 0)=
      ∑ M : {M : Finset (A×A) // M∈matchingFamily}, (if E M.val U then (1:ℝ) else 0)*
        (if F M.val V then (1:ℝ) else 0)*P M.val := by
    rw [Finset.sum_subtype _ (fun _=>Iff.rfl)]
    apply Finset.sum_congr rfl
    intro M _
    by_cases he : E M.val U <;> by_cases hf : F M.val V <;> simp [he,hf]
  change uniformMean (fun U : Ω => uniformMean (fun V : Ω => ∑ M∈matchingFamily, if E M U ∧ F M V then P M else 0))≤_
  simp_rw [hs,uniformMean_sum]
  conv_rhs => rw [Finset.sum_subtype _ (fun _=>Iff.rfl)]
  apply Finset.sum_le_sum
  intro M _
  have hMean : uniformMean (fun U : Ω => uniformMean (fun V : Ω =>
      (if E M.val U then (1:ℝ) else 0)*(if F M.val V then (1:ℝ) else 0)*P M.val)) =
      uniformProb (E M.val)*uniformProb (F M.val)*P M.val := by
    unfold uniformProb
    have hi (U : Ω) : uniformMean (fun V : Ω =>
        (if E M.val U then (1:ℝ) else 0)*(if F M.val V then (1:ℝ) else 0)*P M.val) =
        ((if E M.val U then (1:ℝ) else 0)*P M.val)*uniformMean (fun V : Ω => if F M.val V then (1:ℝ) else 0) := by
      rw [show (fun V : Ω => (if E M.val U then (1:ℝ) else 0)*(if F M.val V then (1:ℝ) else 0)*P M.val) =
        fun V : Ω => ((if E M.val U then (1:ℝ) else 0)*P M.val)*(if F M.val V then (1:ℝ) else 0) from funext (fun V => by ring)]
      exact uniformMean_mul_const _ _
    simp_rw [hi]
    rw [show (fun U : Ω => ((if E M.val U then (1:ℝ) else 0)*P M.val)*uniformMean (fun V : Ω => if F M.val V then (1:ℝ) else 0)) =
      fun U : Ω => (P M.val*uniformMean (fun V : Ω => if F M.val V then (1:ℝ) else 0))*(if E M.val U then (1:ℝ) else 0) from funext (fun U => by ring),uniformMean_mul_const]
    ring
  rw [hMean]
  have hp : 0≤P M.val := Finset.prod_nonneg (fun e _=>hw e)
  apply mul_le_mul_of_nonneg_right _ hp
  apply mul_le_mul
  · exact markedContain_probability_le a (leftEndpoints M.val) hk hkr hr
  · exact markedContain_probability_le a (rightEndpoints M.val) hk hkr hr
  · unfold uniformProb uniformMean; positivity
  · positivity

omit [Fintype A] in
/-- A matching has no repeated endpoints, so each endpoint inclusion factor
can be assigned once to its unique incident edge. -/
theorem marked_matching_charge (a : A) (M : Finset (A×A))
    (hM : isMatching M) (θ : ℝ) (w : A×A→ℝ) :
    θ^((leftEndpoints M).erase a).card * θ^((rightEndpoints M).erase a).card *
      ∏ e∈M,w e =
    ∏ e∈M, (θ^(if e.1=a then 0 else 1:ℕ)*θ^(if e.2=a then 0 else 1:ℕ)*w e) := by
  classical
  have hL : (leftEndpoints M).erase a=(M.filter (fun e=>e.1≠a)).image Prod.fst := by
    ext x
    simp only [leftEndpoints,Finset.mem_erase,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨hne,e,he,rfl⟩
      exact ⟨e,⟨he,hne⟩,rfl⟩
    · rintro ⟨e,⟨he,hne⟩,rfl⟩
      exact ⟨hne,e,he,rfl⟩
  have hR : (rightEndpoints M).erase a=(M.filter (fun e=>e.2≠a)).image Prod.snd := by
    ext x
    simp only [rightEndpoints,Finset.mem_erase,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨hne,e,he,rfl⟩
      exact ⟨e,⟨he,hne⟩,rfl⟩
    · rintro ⟨e,⟨he,hne⟩,rfl⟩
      exact ⟨hne,e,he,rfl⟩
  have hl : ((leftEndpoints M).erase a).card=(M.filter fun e=>e.1≠a).card := by
    rw [hL,Finset.card_image_of_injOn]
    exact fun p hp q hq he=>hM.1 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 he
  have hr : ((rightEndpoints M).erase a).card=(M.filter fun e=>e.2≠a).card := by
    rw [hR,Finset.card_image_of_injOn]
    exact fun p hp q hq he=>hM.2 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 he
  have heL : (∏ e∈M,θ^(if e.1=a then 0 else 1:ℕ)) = θ^((M.filter fun e=>e.1≠a).card) := by
    rw [←Finset.prod_const]
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro e _
    by_cases h : e.1=a <;> simp [h]
  have heR : (∏ e∈M,θ^(if e.2=a then 0 else 1:ℕ)) = θ^((M.filter fun e=>e.2≠a).card) := by
    rw [←Finset.prod_const]
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro e _
    by_cases h : e.2=a <;> simp [h]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,heL,heR,hl,hr]

/-- Pure matching charge bound for actual ordinary row overlap. -/
theorem marked_overlap_polynomial_bound {X Y : Type u} {d : ℕ} {Z : Fin d→Type u}
    [Fintype (Tuple Z)] [Nonempty (Tuple Z)]
    (T : SolvedTable X A Z Y) (x y : X) (hxy : x≠y) (a : A)
    (τ θ H : ℝ) (hτ : 0≤τ) (hθ : 0≤θ) (hH : overlapTotal T x y≤H) :
    matchingPolynomial (fun e : A×A => θ^(if e.1=a then 0 else 1:ℕ)*
      θ^(if e.2=a then 0 else 1:ℕ)*(τ*overlapG T x y e.1 e.2)) ≤
      Real.exp (τ*θ^2*H)*(1+τ*θ*markedLeftOverlap T x y a)*
        (1+τ*θ*markedRightOverlap T x y a) := by
  classical
  let w (e : A×A) := θ^(if e.1=a then 0 else 1:ℕ)*
    θ^(if e.2=a then 0 else 1:ℕ)*(τ*overlapG T x y e.1 e.2)
  have hw (e : A×A) : 0≤w e := by unfold w; exact mul_nonneg (mul_nonneg (pow_nonneg hθ _) (pow_nonneg hθ _)) (mul_nonneg hτ (overlapG_nonneg T ..))
  let O := (Finset.univ:Finset (A×A)).filter (fun p=>p.1≠a ∧ p.2≠a)
  let L := (Finset.univ:Finset (A×A)).filter (fun p=>p.1=a ∧ p.2≠a)
  let R := (Finset.univ:Finset (A×A)).filter (fun p=>p.1≠a ∧ p.2=a)
  have h0 : w (a,a)=0 := by simp [w,overlapG_distinct_same_symbol T hxy a]
  have hO : (∏ e∈O,(1+w e))≤Real.exp (τ*θ^2*H) := by
    calc
      _ ≤ (∏ e∈O,Real.exp (w e)) := Finset.prod_le_prod₀ (fun e _=>by linarith [hw e])
        (fun e _=>by simpa [add_comm] using Real.add_one_le_exp (w e))
      _ = Real.exp (∑ e∈O,w e) := by rw [Real.exp_sum]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have he : ∀ e∈O,w e=τ*θ^2*overlapG T x y e.1 e.2 := by
          intro e he
          obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp he).2
          simp [w,h1,h2]; ring
        calc
          _ = τ*θ^2*(∑ e∈O,overlapG T x y e.1 e.2) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl he
          _ ≤ τ*θ^2*(∑ e : A×A,overlapG T x y e.1 e.2) := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>overlapG_nonneg T ..)) (by positivity)
          _ ≤ _ := by
            rw [Fintype.sum_prod_type]
            exact mul_le_mul_of_nonneg_left hH (by positivity)
  have hL : (∑ e∈L,w e)=τ*θ*markedLeftOverlap T x y a := by
    let f : A↪A×A := ⟨fun c=>(a,c),fun x y h=>congrArg Prod.snd h⟩
    have he : L=(Finset.univ.erase a).map f := by
      ext e
      simp only [L,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,Finset.mem_erase]
      constructor
      · rintro ⟨h1,h2⟩
        exact ⟨e.2,⟨h2,True.intro⟩,Prod.ext h1.symm rfl⟩
      · rintro ⟨c,⟨hc,_⟩,rfl⟩
        exact ⟨rfl,hc⟩
    rw [he,Finset.sum_map]
    unfold markedLeftOverlap
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    change w (a,c)=_
    simp [w,(Finset.mem_erase.mp hc).1]
    ring
  have hR : (∑ e∈R,w e)=τ*θ*markedRightOverlap T x y a := by
    let f : A↪A×A := ⟨fun c=>(c,a),fun x y h=>congrArg Prod.fst h⟩
    have he : R=(Finset.univ.erase a).map f := by
      ext e
      simp only [R,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,Finset.mem_erase]
      constructor
      · rintro ⟨h1,h2⟩
        exact ⟨e.1,⟨h1,True.intro⟩,Prod.ext rfl h2.symm⟩
      · rintro ⟨c,⟨hc,_⟩,rfl⟩
        exact ⟨hc,rfl⟩
    rw [he,Finset.sum_map]
    unfold markedRightOverlap
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    change w (c,a)=_
    simp [w,(Finset.mem_erase.mp hc).1]
    ring
  have hb := two_distinguished_matching_bound a a w hw
  rw [←matchingPolynomial_eq_sigma] at hb
  change matchingPolynomial w≤(∏ e∈O,(1+w e))*(w (a,a)+(1+(∑ e∈L,w e))*(1+(∑ e∈R,w e))) at hb
  rw [h0,zero_add,hL,hR] at hb
  apply hb.trans
  have hLp : 0≤1+τ*θ*markedLeftOverlap T x y a := by
    have h := (markedLeft_right_bounds T x y a).1
    positivity
  have hRp : 0≤1+τ*θ*markedRightOverlap T x y a := by
    have h := (markedLeft_right_bounds T x y a).2.2.1
    positivity
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hO (mul_nonneg hLp hRp)

end SharpSparseBases
