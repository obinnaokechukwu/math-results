module

public import DoubleCritical.PrivateCover.GreedyIncidence
public import DoubleCritical.PrivateCover.BinaryScalar
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod

/-!
# Actual finite affine blocking set and the span-intersection mechanism

Three affine equations describe a nonempty codimension ≤3 affine space;
listing padded descriptions is sufficient even if descriptions repeat.
The exact count is ≤2^(6j+3) in binary dimension 2j. Each nonempty
description has ≥1/8 of all points by rank-nullity and translation.
GreedyIncidence constructs D, not an assumed probabilistic object.
For the actual direction spaces of the private regions (kernels of two
equations), a separating functional on the subspace would give a
nonempty unhit triple equation; hence D minus zero spans their
intersections. Arbitrary codimension-two subspace representation is a
separate quotient/basis equivalence, not used as an unproved assertion.
-/

@[expose] public section
namespace DoubleCritical.PrivateCover

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V] [Fintype V] [DecidableEq V]

abbrev BinaryEquation (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] :=
  (V→ₗ[ZMod 2] ZMod 2) × ZMod 2

abbrev TripleEquation (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] :=
  BinaryEquation V × BinaryEquation V × BinaryEquation V

def tripleLinear (t : TripleEquation V) :
    V→ₗ[ZMod 2] (ZMod 2 × ZMod 2 × ZMod 2) :=
  t.1.1.prod (t.2.1.1.prod t.2.2.1)

def tripleValue (t : TripleEquation V) : ZMod 2 × ZMod 2 × ZMod 2 :=
  (t.1.2,t.2.1.2,t.2.2.2)

noncomputable def solutions (t : TripleEquation V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => tripleLinear t x=tripleValue t)

omit [FiniteDimensional (ZMod 2) V] [DecidableEq V] in
theorem mem_solutions (t : TripleEquation V) (x : V) :
    x∈solutions t ↔ tripleLinear t x=tripleValue t := by
  classical simp [solutions]

omit [FiniteDimensional (ZMod 2) V] [DecidableEq V] in
theorem mem_solutions_equations (t : TripleEquation V) (x : V) :
    x∈solutions t ↔ t.1.1 x=t.1.2 ∧ t.2.1.1 x=t.2.1.2 ∧ t.2.2.1 x=t.2.2.2 := by
  rw [mem_solutions]
  change (t.1.1 x,(t.2.1.1 x,t.2.2.1 x))=(t.1.2,(t.2.1.2,t.2.2.2)) ↔ _
  simp only [Prod.mk.injEq]

/-- A nonempty affine fiber is bijective to the kernel by translation
by one solution. -/
noncomputable def solutionsKernelEquiv (t : TripleEquation V)
    (p : V) (hp : p∈solutions t) :
    ↥(solutions t) ≃ LinearMap.ker (tripleLinear t) where
  toFun x := ⟨x.val-p,by
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact ((mem_solutions t x).mp x.property).trans ((mem_solutions t p).mp hp).symm⟩
  invFun x := ⟨x.val+p,by
    rw [mem_solutions,map_add,LinearMap.mem_ker.mp x.property,zero_add]
    exact (mem_solutions t p).mp hp⟩
  left_inv x := Subtype.ext (sub_add_cancel _ _)
  right_inv x := Subtype.ext (add_sub_cancel_right _ _)

omit [FiniteDimensional (ZMod 2) V] [DecidableEq V] in
theorem solution_card_kernel (t : TripleEquation V) (p : V) (hp : p∈solutions t) :
    (solutions t).card = Nat.card (LinearMap.ker (tripleLinear t)) := by
  calc
    (solutions t).card=Nat.card ↥(solutions t) := by
      rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    _=Nat.card (LinearMap.ker (tripleLinear t)) :=
      Nat.card_congr (solutionsKernelEquiv t p hp)

omit [DecidableEq V] in
/-- Every nonempty triple description contains at least one eighth of
the universe. This proves the exact input density for GreedyIncidence. -/
theorem solution_density (t : TripleEquation V) (h : (solutions t).Nonempty) :
    Fintype.card V ≤ 8*(solutions t).card := by
  obtain ⟨p,hp⟩ := h
  have hdim := LinearMap.finrank_range_add_finrank_ker (tripleLinear t)
  have hle := Submodule.finrank_le (LinearMap.range (tripleLinear t))
  have hout : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2 × ZMod 2)=3 := by
    simp [Module.finrank_prod,Module.finrank_self]
  rw [hout] at hle
  let k := Module.finrank (ZMod 2) (LinearMap.ker (tripleLinear t))
  have hk : Module.finrank (ZMod 2) V≤k+3 := by
    change Module.finrank (ZMod 2) (LinearMap.range (tripleLinear t))+k=
      Module.finrank (ZMod 2) V at hdim
    omega
  rw [Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card,
    solution_card_kernel t p hp,Module.natCard_eq_pow_finrank (K:=ZMod 2),
    Nat.card_eq_fintype_card (α:=ZMod 2),ZMod.card]
  change 2^Module.finrank (ZMod 2) V≤8*2^k
  calc
    2^Module.finrank (ZMod 2) V≤2^(k+3) := Nat.pow_le_pow_right (by decide) hk
    _=8*2^k := by rw [pow_add, Nat.mul_comm]; rfl

omit [Fintype V] [DecidableEq V] in
/-- The ordinary cardinal bound on padded descriptions. The exact finite
dual cardinal comes from Mathlib's linear-map finrank and module cardinal
formula, not an enumerated list of affine spaces. -/
theorem triple_equation_count [Fintype (V→ₗ[ZMod 2] ZMod 2)] (j : ℕ)
    (hdim : Module.finrank (ZMod 2) V=2*j) :
    Fintype.card (TripleEquation V)=2^(6*j+3) := by
  have hcard : Fintype.card (V→ₗ[ZMod 2] ZMod 2)=2^(2*j) := by
    rw [← Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K:=ZMod 2),
      Module.finrank_linearMap_self,hdim,
      Nat.card_eq_fintype_card (α:=ZMod 2),ZMod.card]
  simp only [TripleEquation,BinaryEquation,Fintype.card_prod,hcard,ZMod.card]
  calc
    _ = 2 ^ ((2*j+1) + ((2*j+1)+(2*j+1))) := by
      simp only [pow_add, pow_one]
    _ = _ := by
      congr 1
      omega

/-- Actual D hitting every nonempty three-equation description, at most
48j, by the proven finite greedy incidence theorem. -/
theorem affine_blocking_set (j : ℕ) (hj : 3≤j)
    (hdim : Module.finrank (ZMod 2) V=2*j) :
    ∃ D : Finset V,D.card≤48*j ∧
      ∀ t : TripleEquation V,(solutions t).Nonempty →
        ∃ v∈D,v∈solutions t := by
  classical
  let : Finite (V→ₗ[ZMod 2] ZMod 2) :=
    Finite.of_injective (fun f : V→ₗ[ZMod 2] ZMod 2 => (f:V→ZMod 2))
      DFunLike.coe_injective
  let : Fintype (V→ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
  let F : Finset (TripleEquation V) := Finset.univ.filter (fun t => (solutions t).Nonempty)
  have hF : F.card≤2^(6*j+3) := by
    exact (Finset.card_le_univ F).trans_eq (triple_equation_count j hdim)
  have hS : ∀ t∈F,Fintype.card V≤8*(solutions t).card :=
    fun t ht => solution_density t (Finset.mem_filter.mp ht).2
  obtain ⟨D,hD,hcover⟩ := greedy_hit j hj F solutions hS hF
  exact ⟨D,hD,fun t ht => hcover t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩)⟩

omit [FiniteDimensional (ZMod 2) V] in
/-- A direction space of any actual two-equation region is spanned by
the nonzero selected directions in that space. Nonzero separating
functional extended to the ambient space would give the third affine
equation, contradicting D meeting all nonempty triple solutions. -/
theorem blocking_span_two_kernel (D : Finset V)
    (hD : ∀ t : TripleEquation V,(solutions t).Nonempty →
      ∃ v∈D,v∈solutions t)
    (ψ χ : V→ₗ[ZMod 2] ZMod 2) :
    let W := LinearMap.ker (ψ.prod χ)
    Submodule.span (ZMod 2) {x:W | x.val∈D.erase 0}=⊤ := by
  classical
  let W := LinearMap.ker (ψ.prod χ)
  let T : Submodule (ZMod 2) W :=
    Submodule.span (ZMod 2) {x:W | x.val∈D.erase 0}
  change T=⊤
  by_contra hne
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_lt_top T (lt_of_le_of_ne le_top hne)
  obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp hf
  change f x≠0 at hx
  have hx1 : f x=1 := (binary_scalar_cases (f x)).resolve_left hx
  obtain ⟨g,hg⟩ := f.exists_extend
  have hfg (y : W) : g y.val=f y := LinearMap.congr_fun hg y
  let t : TripleEquation V := ((ψ,0),(χ,0),(g,1))
  have hxW : ψ x.val=0 ∧ χ x.val=0 := by
    have hh := LinearMap.mem_ker.mp x.property
    change (ψ x.val,χ x.val)=(0,0) at hh
    exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩
  have hs : (solutions t).Nonempty := by
    refine ⟨x.val,(mem_solutions_equations t x.val).mpr ?_⟩
    exact ⟨hxW.1,hxW.2,(hfg x).trans hx1⟩
  obtain ⟨v,hv,hvs⟩ := hD t hs
  obtain ⟨hvψ,hvχ,hvg⟩ := (mem_solutions_equations t v).mp hvs
  have hvW : v∈W := by
    apply LinearMap.mem_ker.mpr
    change (ψ v,χ v)=(0,0)
    rw [hvψ,hvχ]
  let y : W := ⟨v,hvW⟩
  have hv0 : v≠0 := by
    intro he
    rw [he,map_zero] at hvg
    exact zero_ne_one hvg
  have hyT : y∈T := Submodule.subset_span (Finset.mem_erase.mpr ⟨hv0,hv⟩)
  have hfy : f y=0 := LinearMap.mem_ker.mp (hker hyT)
  have : g v=0 := (hfg y).trans hfy
  exact zero_ne_one (this.symm.trans hvg)

end DoubleCritical.PrivateCover
