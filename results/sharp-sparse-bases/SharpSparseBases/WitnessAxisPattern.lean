module
public import SharpSparseBases.WitnessMatchPartition
public import SharpSparseBases.WeightedMatchPolynomial
public import SharpSparseBases.WitnessProbability
import all SharpSparseBases.WitnessProbability
import all SharpSparseBases.WitnessGreedy

/-! # Exact collision patterns of independent injections -/
@[expose] public section
namespace SharpSparseBases
open WeightedMarked
universe u v
variable {U : Type u} {V : Type v} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
variable {b k n : ℕ}

def axisOverlap (f : U ↪ Fin b) (g : V ↪ Fin b) : Finset (U×V) :=
  Finset.univ.filter fun p => f p.1 = g p.2

theorem axisOverlap_eq_matching (f : U ↪ Fin b) (g : V ↪ Fin b) :
    axisOverlap f g = matchingEdges (actualSlotDomain f g) (actualSlotPartner f g) := by
  classical
  ext p
  obtain ⟨u,v⟩ := p
  simp only [axisOverlap,Finset.mem_filter,Finset.mem_univ,true_and,matchingEdges_mem]
  constructor
  · intro h
    have hv : v∈actualSlotDomain f g := (actualSlotDomain_mem f g _).mpr
      (Finset.mem_map.mpr ⟨u,Finset.mem_univ _,h⟩)
    exact ⟨hv,f.injective ((actualSlotPartner_spec f g ⟨v,hv⟩).trans h.symm)⟩
  · rintro ⟨hv,hu⟩
    rw [←hu,actualSlotPartner_spec]

omit [Fintype U] [Fintype V] in
theorem matchingEdges_card (D : Finset V) (m : {v // v∈D} ↪ U) :
    (matchingEdges D m).card=D.card := by
  classical
  unfold matchingEdges
  rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Prod.snd h)),Finset.card_attach]

/-- Realized exact patterns are themselves matchings. -/
theorem axisOverlap_isMatching (f : U ↪ Fin b) (g : V ↪ Fin b) :
    isMatching (axisOverlap f g) := by rw [axisOverlap_eq_matching]; exact matchingEdges_isMatching _ _

/-- Exact fibre probability for an arbitrary specified edge set, with impossible
patterns contributing zero. -/
theorem axisOverlap_exact_prob_le (hU : Fintype.card U=k) (hV : Fintype.card V=k)
    (hkb : k≤b) (f : U ↪ Fin b) (E : Finset (U×V)) :
    uniformProb (fun g : V ↪ Fin b => axisOverlap f g=E) ≤
      1/((b-k+1:ℕ):ℝ)^E.card := by
  classical
  by_cases h : ∃ g : V ↪ Fin b,axisOverlap f g=E
  · obtain ⟨g₀,hg₀⟩ := h
    let D := actualSlotDomain f g₀
    let m := actualSlotPartner f g₀
    have he : E=matchingEdges D m := hg₀.symm.trans (axisOverlap_eq_matching f g₀)
    have hm : E.card=D.card := by rw [he,matchingEdges_card]
    have hMap : {g : V ↪ Fin b // axisOverlap f g=E} ↪ exactSlotMatch f D m := by
      refine ⟨fun g => ⟨g.val,?_,?_⟩,?_⟩
      · intro v
        have hh : (m v,v.val)∈E := he.symm ▸ (matchingEdges_mem D m _ _).mpr ⟨v.property,rfl⟩
        rw [←g.property,axisOverlap] at hh
        exact ((Finset.mem_filter.mp hh).2).symm
      · intro v hv
        obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hv
        have hE : (u,v.val)∈E := g.property ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩
        rw [he,matchingEdges_mem] at hE
        obtain ⟨hj,_⟩ := hE
        exact v.property hj
      · intro g h he'
        exact Subtype.ext (congrArg (fun g : exactSlotMatch f D m => g.val) he')
    rw [uniformProb_eq_card]
    have hle : (Fintype.card {g : V ↪ Fin b // axisOverlap f g=E}:ℝ) ≤
        Fintype.card (exactSlotMatch f D m) := by exact_mod_cast Fintype.card_le_of_embedding hMap
    rw [hm]
    exact (div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)).trans
      ((exactSlotMatch_probability hU hV hkb f D m).2.1.trans
        ((exactSlotMatch_probability hU hV hkb f D m).2.2.1 ▸
          (exactSlotMatch_probability hU hV hkb f D m).2.2.2))
  · push Not at h
    have he : (fun g : V ↪ Fin b => axisOverlap f g=E)=fun _=>False :=
      funext fun g => propext (iff_false_intro (h g))
    rw [he]
    have hz : uniformProb (fun _ : V ↪ Fin b => False)=0 := by
      unfold uniformProb uniformMean
      simp
    rw [hz]; positivity

/-- Uniform events defined by one separate condition on each independent axis. -/
theorem uniformProb_pi {I : Type*} [Fintype I] [DecidableEq I] {β : I→Type*} [∀ i,Fintype (β i)]
    (P : ∀ i,β i→Prop) :
    uniformProb (fun g : ∀ i,β i => ∀ i,P i (g i)) = ∏ i,uniformProb (P i) := by
  classical
  let e : {g : ∀ i,β i // ∀ i,P i (g i)} ≃ (∀ i,{g : β i // P i g}) :=
    ⟨fun g i => ⟨g.val i,g.property i⟩,fun g => ⟨fun i=> (g i).val,fun i=>(g i).property⟩,
      fun g => by cases g; rfl,fun g => by funext i; exact Subtype.ext rfl⟩
  rw [uniformProb_eq_card,Fintype.card_congr e,Fintype.card_pi,Fintype.card_pi]
  simp only [uniformProb_eq_card,Nat.cast_prod,Finset.prod_div_distrib]

/-- Actual coloured edges are tagged by axis. -/
def coloredOverlap (f : Fin n→(U ↪ Fin b)) (g : Fin n→(V ↪ Fin b)) :
    Finset (Fin n × (U×V)) :=
  Finset.univ.filter fun p => f p.1 p.2.1 = g p.1 p.2.2

def axisSlice (E : Finset (Fin n × (U×V))) (i : Fin n) : Finset (U×V) :=
  Finset.univ.filter fun p => (i,p)∈E

theorem coloredOverlap_slice (f : Fin n→(U ↪ Fin b)) (g : Fin n→(V ↪ Fin b)) (i : Fin n) :
    axisSlice (coloredOverlap f g) i=axisOverlap (f i) (g i) := by
  ext p; simp [axisSlice,coloredOverlap,axisOverlap]

theorem axisSlice_card_sum (E : Finset (Fin n × (U×V))) :
    (∑ i, (axisSlice E i).card)=E.card := by
  classical
  have he : (Finset.univ : Finset (Fin n)).sigma (fun i=>axisSlice E i) =
      E.map ⟨fun p => ⟨p.1,p.2⟩,fun p q h=>Prod.ext (congrArg Sigma.fst h)
        (by simpa using congrArg (fun s : Σ _i : Fin n,U×V => s.2) h)⟩ := by
    ext p
    constructor
    · intro hp
      have hp' := (Finset.mem_sigma.mp hp).2
      exact Finset.mem_map.mpr ⟨(p.1,p.2),(Finset.mem_filter.mp hp').2,rfl⟩
    · intro hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩⟩
  rw [←Finset.card_sigma,he,Finset.card_map]

theorem coloredOverlap_exact_prob_le (hU : Fintype.card U=k) (hV : Fintype.card V=k)
    (hkb : k≤b) (f : Fin n→(U ↪ Fin b)) (E : Finset (Fin n × (U×V))) :
    uniformProb (fun g : Fin n→(V ↪ Fin b) => coloredOverlap f g=E) ≤
      1/((b-k+1:ℕ):ℝ)^E.card := by
  classical
  have he : (fun g : Fin n→(V ↪ Fin b) => coloredOverlap f g=E) =
      fun g => ∀ i,axisOverlap (f i) (g i)=axisSlice E i := by
    funext g
    apply propext
    constructor
    · intro h i; rw [←h,coloredOverlap_slice]
    · intro h
      ext p
      obtain ⟨i,p⟩ := p
      have hh := congrArg (fun S : Finset (U×V) => p∈S) (h i)
      simpa [coloredOverlap,axisOverlap,axisSlice] using (Iff.of_eq hh)
  rw [he,uniformProb_pi (β:=fun _ : Fin n => V ↪ Fin b) (fun i g => axisOverlap (f i) g=axisSlice E i)]
  calc
    _ ≤ ∏ i : Fin n, 1/((b-k+1:ℕ):ℝ)^(axisSlice E i).card :=
      Finset.prod_le_prod₀ (fun i _ => by unfold uniformProb uniformMean; positivity)
        (fun i _=>axisOverlap_exact_prob_le hU hV hkb (f i) _)
    _ = _ := by rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,axisSlice_card_sum]; simp

end SharpSparseBases
