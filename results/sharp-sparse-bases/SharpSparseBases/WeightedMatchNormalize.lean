module
public import SharpSparseBases.WeightedMatchLaw

@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.WeightedMarked

noncomputable def referenceWeight {U V : Type*} {N : ℕ}
    (S : U → Finset (Fin N)) (T : V → Finset (Fin N)) (a : U→ℝ) (a' : V→ℝ)
    (B : ℝ) (u : U) (v : V) : ℝ :=
  N*((S u ∩ T v).card:ℝ)/(B*a u*a' v)

theorem fixed_overlap_reference {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {N b : ℕ} (hN : 0<N) (f : U ↪ Fin b) (g : V ↪ Fin b)
    (S : U → Finset (Fin N)) (T : V → Finset (Fin N))
    (a : U→ℝ) (a' : V→ℝ)
    (ha : ∀u,0<a u) (ha' : ∀v,0<a' v)
    (hS : ∀u,(S u).card≤a u) (hT : ∀v,(T v).card≤a' v)
    (D : Finset V) (m : {v // v∈D} ↪ U)
    (hm : ∀ v : {v // v∈D}, f (m v)=g v.val)
    (hD : ∀ v, v∈D ↔ g v∈injectionSlots f) :
    average (fun Y : Sample N b=>indicator ((∀u,Y (f u) ∈ S u) ∧ ∀v,Y (g v)∈T v)) ≤
      (∏ u,a u/N)*(∏ v,a' v/N)*(∏ v : {v // v∈D},referenceWeight S T a a' 1 (m v) v.val) := by
  classical
  rw [fixed_overlap_probability hN f g S T D m hm hD]
  have hN' : 0<(N:ℝ) := by positivity
  let E : Finset U := D.attach.map m
  have hE : ∀u,u∈E ↔ f u∈injectionSlots g := by
    intro u
    constructor
    · intro hu
      obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hu
      exact Finset.mem_map.mpr ⟨v.val,Finset.mem_univ _,(hm v).symm⟩
    · intro hu
      obtain ⟨v,_,hv⟩ := Finset.mem_map.mp hu
      have hvD : v∈D := (hD v).mpr (Finset.mem_map.mpr ⟨u,Finset.mem_univ _,hv.symm⟩)
      exact Finset.mem_map.mpr ⟨⟨v,hvD⟩,Finset.mem_attach _ _, f.injective ((hm ⟨v,hvD⟩).trans hv)⟩
  have hfilter : Finset.univ.filter (fun u=>f u∉injectionSlots g)= Finset.univ \ E := by
    ext u
    simp [hE u]
  have hfilter' : Finset.univ.filter (fun v=>v∉D)=Finset.univ \ D := by ext v; simp
  rw [hfilter,hfilter']
  have h1 : (∏ u∈Finset.univ \ E,((S u).card:ℝ)/N) ≤ ∏ u∈Finset.univ \ E,a u/N :=
    Finset.prod_le_prod₀ (fun _ _=>by positivity) (fun u _=>div_le_div_of_nonneg_right (hS u) hN'.le)
  have h2 : (∏ v∈Finset.univ \ D,((T v).card:ℝ)/N) ≤ ∏ v∈Finset.univ \ D,a' v/N :=
    Finset.prod_le_prod₀ (fun _ _=>by positivity) (fun v _=>div_le_div_of_nonneg_right (hT v) hN'.le)
  have htail : (∏ v : {v // v∈D}, ((S (m v) ∩ T v.val).card:ℝ)/N) =
      (∏ v : {v // v∈D},a (m v)/N)*(∏ v : {v // v∈D},a' v.val/N)*
        (∏ v : {v // v∈D},referenceWeight S T a a' 1 (m v) v.val) := by
    rw [←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro v _
    unfold referenceWeight
    field_simp [(ha (m v)).ne',(ha' v.val).ne',hN'.ne']
  have hEprod : (∏ u∈E,a u/N)=∏ v : {v // v∈D},a (m v)/N := by
    simp [E,Finset.prod_map]
  have hDprod : (∏ v∈D,a' v/N)=∏ v : {v // v∈D},a' v.val/N := by
    rw [←Finset.prod_attach]
    rfl
  calc
    _ ≤ (∏ u∈Finset.univ \ E,a u/N)*(∏ v∈Finset.univ \ D,a' v/N)*
        (∏ v : {v // v∈D}, ((S (m v) ∩ T v.val).card:ℝ)/N) :=
      mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (Finset.prod_nonneg (fun u _=>div_nonneg (ha u).le hN'.le))) (by positivity)
    _ = _ := by
      rw [htail,←hEprod,←hDprod]
      rw [←Finset.prod_sdiff (Finset.subset_univ E),←Finset.prod_sdiff (Finset.subset_univ D)]
      ring


theorem referenceWeight_nonneg {U V : Type*} {N:ℕ}
    (S:U→Finset (Fin N)) (T:V→Finset (Fin N)) (a:U→ℝ) (a':V→ℝ)
    (B:ℝ) (u:U) (v:V) (ha:0≤a u) (ha':0≤a' v) (hB:0≤B) :
    0≤referenceWeight S T a a' B u v := by
  unfold referenceWeight
  positivity

theorem referenceWeight_scale {U V : Type*} [Fintype U] [Fintype V] {N:ℕ}
    (S:U→Finset (Fin N)) (T:V→Finset (Fin N)) (a:U→ℝ) (a':V→ℝ)
    (B:ℝ) (D:Finset V) (m:↥D ↪ U) :
    (∏ v : ↥D,referenceWeight S T a a' B (m v) v.val) =
      (∏ v : ↥D,referenceWeight S T a a' 1 (m v) v.val)/B^D.card := by
  have h (v:↥D) : referenceWeight S T a a' B (m v) v.val =
    referenceWeight S T a a' 1 (m v) v.val / B := by
      unfold referenceWeight
      simp only [one_mul,div_div]
      congr 1
      ring
  simp_rw [h,Finset.prod_div_distrib]
  simp

theorem average_fixed_injection_matching {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {N b k:ℕ}
    (hN:0<N) (hU:Fintype.card U=k) (hV:Fintype.card V=k) (hkb:k≤b)
    (f:U ↪ Fin b) (S:U→Finset (Fin N)) (T:V→Finset (Fin N))
    (a:U→ℝ) (a':V→ℝ) (ha:∀u,0<a u) (ha':∀v,0<a' v)
    (hS:∀u,(S u).card≤a u) (hT:∀v,(T v).card≤a' v) :
    average (fun g : V ↪ Fin b =>
      average (fun Y : Sample N b=>indicator ((∀u,Y (f u) ∈ S u) ∧ ∀v,Y (g v)∈T v))) ≤
      (∏ u,a u/N)*(∏ v,a' v/N)*
        (∑ D:Finset V,∑ m:↥D ↪ U,∏ v:↥D,referenceWeight S T a a' (b-k+1:ℕ) (m v) v.val) := by
  classical
  let ref : ℝ := (∏ u,a u/N)*(∏ v,a' v/N)
  have href : 0≤ref := mul_nonneg (Finset.prod_nonneg (fun u _=>div_nonneg (ha u).le (by positivity))) (Finset.prod_nonneg (fun v _=>div_nonneg (ha' v).le (by positivity)))
  have hcard : 0 < (Fintype.card (V ↪ Fin b):ℝ) := by
    rw [Fintype.card_embedding_eq,Fintype.card_fin,hV]
    exact_mod_cast Nat.descFactorial_pos.mpr hkb
  unfold average
  -- Keep the innermost average as the actual sample probability.
  change (∑ g : V ↪ Fin b, average (fun Y : Sample N b=>indicator ((∀u,Y (f u) ∈ S u) ∧ ∀v,Y (g v)∈T v)))/_ ≤ _
  rw [sum_exactSlotMatchPartition f]
  simp only [Finset.sum_div]
  change _ ≤ ref*_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro D _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m _
  let w := ∏ v:↥D,referenceWeight S T a a' 1 (m v) v.val
  have hw : 0≤w := Finset.prod_nonneg (fun v _=>referenceWeight_nonneg S T a a' 1 (m v) v.val (ha _).le (ha' _).le zero_le_one)
  have bound : ∀ g : exactSlotMatch f D m,
      average (fun Y : Sample N b=>indicator ((∀u,Y (f u) ∈ S u) ∧ ∀v,Y (g.val v)∈T v)) ≤ ref*w := by
    intro g
    apply fixed_overlap_reference hN f g.val S T a a' ha ha' hS hT D m
    · intro v
      exact (g.property.1 v).symm
    · intro v
      exact (Iff.of_eq (congrArg (fun E : Finset V=>v∈E) (exactSlotMatch_domain f D m g))).symm.trans (actualSlotDomain_mem f g.val v)
  have hb := Finset.sum_le_sum (fun g (_:g∈(Finset.univ : Finset (exactSlotMatch f D m)))=>bound g)
  have hprob := exactSlotMatch_probability hU hV hkb f D m
  have hprob' := hprob.2.1.trans (hprob.2.2.1 ▸ hprob.2.2.2)
  calc
    _ ≤ (Fintype.card (exactSlotMatch f D m):ℝ)*(ref*w)/(Fintype.card (V ↪ Fin b):ℝ) := by
      rw [←Finset.sum_div]
      apply div_le_div_of_nonneg_right _ hcard.le
      simpa [Finset.sum_const,nsmul_eq_mul] using hb
    _ = ref*w*((Fintype.card (exactSlotMatch f D m):ℝ)/(Fintype.card (V ↪ Fin b):ℝ)) := by ring
    _ ≤ ref*w*(1/((b-k+1:ℕ):ℝ)^D.card) := mul_le_mul_of_nonneg_left hprob' (mul_nonneg href hw)
    _ = _ := by rw [referenceWeight_scale]; change ref*w*(1/_) = ref*(w/_); ring

end SharpSparseBases.WeightedMarked
