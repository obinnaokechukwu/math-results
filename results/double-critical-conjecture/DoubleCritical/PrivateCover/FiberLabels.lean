module

public import DoubleCritical.PrivateCover.Grouping
public import DoubleCritical.PrivateCover.PairPrivateCover

/-!
# Exact transport from one/two index fibers to alphabet letters

Use the unique cubic fiber of each point, and one fixed surjective
grouping of field labels to letters, with singleton or pair preimages.
The private affine cover for any ordered distinct letters a,b chooses
an actual field fiber of b. No pair-specific change to the reporting map.
-/

@[expose] public section
namespace DoubleCritical.PrivateCover

theorem groupFibers_single_or_pair (E U : Type*) [Fintype E] [Fintype U]
    (hm : 0<Fintype.card U) (hmq : Fintype.card U≤Fintype.card E)
    (hq : Fintype.card E≤2*Fintype.card U) (a : U) :
    ∃ u : E,{x | groupFibers E U hm x=a}={u} ∨
      ∃ v : E,u≠v ∧ {x | groupFibers E U hm x=a}={u,v} := by
  classical
  let e := Fintype.equivFin E
  let g := Fintype.equivFin U
  obtain ⟨i,hi⟩ := groupIndex_fiber_single_or_pair hm hmq hq (g a)
  have hgroup (x : E) :
      groupFibers E U hm x=a ↔ groupIndex hm (e x)=g a := by
    change g.symm (groupIndex hm (e x))=a ↔ _
    constructor
    · intro h
      simpa using congrArg g h
    · intro h
      rw [h,g.symm_apply_apply]
  have heq (x : E) (z : Fin (Fintype.card E)) :
      e x=z ↔ x=e.symm z := by
    constructor
    · intro h
      exact e.injective (by simpa using h)
    · intro h
      rw [h,e.apply_symm_apply]
  refine ⟨e.symm i,?_⟩
  rcases hi with hi | ⟨k,hik,hpair⟩
  · left
    ext x
    change groupFibers E U hm x=a ↔ x=e.symm i
    rw [hgroup,← heq]
    have h := Set.ext_iff.mp hi (e x)
    simpa only [Set.mem_ofPred_eq,Set.mem_singleton_iff] using h
  · right
    refine ⟨e.symm k,(fun h=>hik (e.symm.injective h)),?_⟩
    ext x
    change groupFibers E U hm x=a ↔ x=e.symm i ∨ x=e.symm k
    rw [hgroup,← heq,← heq]
    have h := Set.ext_iff.mp hpair (e x)
    simpa only [Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff] using h

variable {K : Type*} [Field K] [CharP K 2]

/-- The unique field fiber label of a point. -/
noncomputable def fiberName (hCube : Function.Bijective (fun x:K=>x^3))
    (p : K×K) : K :=
  (fiber_unique hCube p).exists.choose

theorem fiberName_spec (hCube : Function.Bijective (fun x:K=>x^3)) (p : K×K) :
    p∈fiber (fiberName hCube p) :=
  (fiber_unique hCube p).exists.choose_spec

theorem fiberName_eq_iff (hCube : Function.Bijective (fun x:K=>x^3))
    (p : K×K) (u : K) : fiberName hCube p=u ↔ p∈fiber u := by
  constructor
  · intro h
    exact h ▸ fiberName_spec hCube p
  · intro hu
    obtain ⟨z,_,hz⟩ := fiber_unique hCube p
    exact (hz _ (fiberName_spec hCube p)).trans (hz _ hu).symm

/-- One common point-to-letter function, independent of forbidden and
desired letters. -/
noncomputable def groupedCarrier {U : Type*} (hCube : Function.Bijective (fun x:K=>x^3))
    (g : K→U) : K×K→U :=
  fun p=>g (fiberName hCube p)

theorem groupedCarrier_surjective {U : Type*}
    (hCube : Function.Bijective (fun x:K=>x^3)) (g : K→U)
    (hg : Function.Surjective g) :
    Function.Surjective (groupedCarrier hCube g) := by
  intro a
  obtain ⟨u,hu⟩ := hg a
  let p : K×K := (0,(0+u)^3+0^3)
  have hp : p∈fiber u := fiber_point u 0
  exact ⟨p,by unfold groupedCarrier; rw [(fiberName_eq_iff hCube p u).mpr hp,hu]⟩

theorem groupedCarrier_single_iff {U : Type*}
    (hCube : Function.Bijective (fun x:K=>x^3)) (g : K→U)
    (a : U) (u : K) (h : {x | g x=a}={u}) (p : K×K) :
    groupedCarrier hCube g p=a ↔ p∈fiber u := by
  have he := Set.ext_iff.mp h (fiberName hCube p)
  simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff] at he
  exact he.trans (fiberName_eq_iff hCube p u)

theorem groupedCarrier_pair_iff {U : Type*}
    (hCube : Function.Bijective (fun x:K=>x^3)) (g : K→U)
    (a : U) (u w : K) (h : {x | g x=a}={u,w}) (p : K×K) :
    groupedCarrier hCube g p=a ↔ p∈fiber u∪fiber w := by
  have he := Set.ext_iff.mp h (fiberName hCube p)
  simp only [Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff] at he
  exact he.trans (or_congr (fiberName_eq_iff hCube p u) (fiberName_eq_iff hCube p w))

variable [Finite K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]

/-- For a single common report map with one/two field fibers per letter,
produce the actual point-private finite affine family for every pair. -/
theorem grouped_affine_private_cover {U : Type*}
    (hCube : Function.Bijective (fun x:K=>x^3)) (g : K→U)
    (hg : Function.Surjective g)
    (hfib : ∀ a : U,∃ u : K,{x | g x=a}={u} ∨
      ∃ w : K,u≠w ∧ {x | g x=a}={u,w})
    (a b : U) (hab : a≠b) :
    ∃ C : Set (Set (K×K)), 
      C.Finite ∧ (∀ F∈C,TwoEquationRegion F) ∧
      (∀ p,groupedCarrier hCube g p≠a ↔ ∃ F∈C,p∈F) ∧
      (∀ F∈C,∃ p∈F,groupedCarrier hCube g p=b ∧ ∀ B∈C,B≠F → p∉B) := by
  obtain ⟨v,hv⟩ := hg b
  obtain ⟨u,hu⟩ := hfib a
  have hdesired (p : K×K) (hp : p∈fiber v) : groupedCarrier hCube g p=b := by
    unfold groupedCarrier
    rw [(fiberName_eq_iff hCube p v).mpr hp,hv]
  rcases hu with hu | ⟨w,huw,hu⟩
  · have hua : g u=a := by
      change u∈{x|g x=a}
      rw [hu];simp
    have huv : u≠v := by intro he; exact hab (hua.symm.trans (by rwa [he]))
    have hc : u+v≠0 := fun h=>huv (CharTwo.add_eq_zero.mp h)
    obtain ⟨C,hfin,hA,hcov,hpriv⟩ := single_affine_private_cover hCube.1 u v hc
    refine ⟨C,hfin,hA,?_,?_⟩
    · intro p
      rw [ne_eq,groupedCarrier_single_iff hCube g a u hu p]
      exact hcov p
    · intro F hF
      obtain ⟨p,hp,hmem,hother⟩ := hpriv F hF
      exact ⟨p,hmem,hdesired p hp,hother⟩
  · have hua : g u=a := by
      change u∈{x|g x=a}
      rw [hu];simp
    have hwa : g w=a := by
      change w∈{x|g x=a}
      rw [hu];simp
    have huv : u≠v := by intro he; exact hab (hua.symm.trans (by rwa [he]))
    have hwv : w≠v := by intro he; exact hab (hwa.symm.trans (by rwa [he]))
    obtain ⟨C,hfin,hA,hcov,hpriv⟩ := pair_affine_private_cover hCube.1 u w v huw huv hwv
    refine ⟨C,hfin,hA,?_,?_⟩
    · intro p
      rw [ne_eq,groupedCarrier_pair_iff hCube g a u w hu p]
      exact hcov p
    · intro F hF
      obtain ⟨p,hp,hmem,hother⟩ := hpriv F hF
      exact ⟨p,hmem,hdesired p hp,hother⟩

end DoubleCritical.PrivateCover
