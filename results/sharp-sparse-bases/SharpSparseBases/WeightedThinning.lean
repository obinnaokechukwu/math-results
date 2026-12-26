module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Weighted covering: line packing and collision spread
The finite distribution is an actual nonnegative mass on the request.
A projection deletes one axis. Line packing prohibits any two retained
points on the same coordinate line. -/
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases
universe u

variable {h : ℕ} {T : Type u} [DecidableEq T] {P : Fin h→Type u}
  [∀ i,DecidableEq (P i)] [∀ i,Fintype (P i)]

/-- Geometry of deleting an actual dependent tuple coordinate. -/
def deleteCoordinate {α : Fin h→Type u} (i : Fin h) (x : ∀ j,α j) :
    ∀ j : {j : Fin h // j≠i}, α j.val := fun j=>x j.val

def LinePacking (π : ∀ i,T→P i) (M : Finset T) : Prop :=
  ∀ i,Set.InjOn (π i) (M : Set T)

def MaximalLinePacking (π : ∀ i,T→P i) (E M : Finset T) : Prop :=
  M⊆E ∧ LinePacking π M ∧ ∀ x∈E,LinePacking π (insert x M) → x∈M

/-- Mass on the actual finite request; atoms outside are irrelevant. -/
def RequestMass (E : Finset T) (μ : T→ℝ) : Prop :=
  (∀ x,0≤μ x) ∧ ∑ x∈E,μ x=1

/-- The mass of an actual projection fibre. -/
def lineMass (π : ∀ i,T→P i) (E : Finset T) (μ : T→ℝ)
    (i : Fin h) (p : P i) : ℝ :=
  ∑ x∈E.filter (fun x=>π i x=p),μ x

/-- Actual probability of projection collision for independent draws. -/
def collisionProbability (π : ∀ i,T→P i) (E : Finset T) (μ : T→ℝ) (i : Fin h) : ℝ :=
  ∑ x∈E,∑ y∈E.filter (fun y=>π i x=π i y),μ x*μ y

omit [DecidableEq T] in
theorem collision_eq_line_squares (π : ∀ i,T→P i) (E : Finset T) (μ : T→ℝ) (i : Fin h) :
    collisionProbability π E μ i=∑ p,(lineMass π E μ i p)^2 := by
  classical
  unfold collisionProbability
  have he (x : T) : ∑ y∈E.filter (fun y=>π i x=π i y),μ x*μ y=
      μ x*lineMass π E μ i (π i x) := by
    unfold lineMass
    rw [Finset.mul_sum]
    have hf : E.filter (fun y=>π i x=π i y)=E.filter (fun y=>π i y=π i x) := by
      ext y;simp [eq_comm]
    rw [hf]
  simp only [he]
  rw [←Finset.sum_fiberwise E (π i) (fun x=>μ x*lineMass π E μ i (π i x))]
  apply Finset.sum_congr rfl
  intro p _
  unfold lineMass
  rw [pow_two,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [(Finset.mem_filter.mp hx).2]

omit [DecidableEq T] [∀ i,DecidableEq (P i)] [∀ i,Fintype (P i)] in
theorem LinePacking.mono {π : ∀ i,T→P i} {M N : Finset T} (hN : LinePacking π N)
    (hMN : M⊆N) : LinePacking π M := fun i _x hx _y hy he=>hN i (hMN hx) (hMN hy) he

omit [∀ i,DecidableEq (P i)] [∀ i,Fintype (P i)] in
theorem linePacking_insert_of_no_conflict {π : ∀ i,T→P i} {M : Finset T}
    (hM : LinePacking π M) {x : T}
    (hNo : ∀ i (y : T),y∈M → π i x≠π i y) : LinePacking π (insert x M) := by
  intro i y hy z hz he
  simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hy hz
  rcases hy with rfl|hy <;> rcases hz with rfl|hz
  · rfl
  · exact (hNo i z hz he).elim
  · exact (hNo i y hy he.symm).elim
  · exact hM i hy hz he

omit [∀ i,Fintype (P i)] in
theorem maximalLinePacking_covers {π : ∀ i,T→P i} {E M : Finset T}
    (hM : MaximalLinePacking π E M) (hh : 0<h) :
    ∀ x∈E,∃ i,∃ y : T,y∈M ∧ π i x=π i y := by
  classical
  intro x hx
  by_cases hxM : x∈M
  · exact ⟨⟨0,hh⟩,x,hxM,rfl⟩
  · by_contra! hNo
    exact hxM (hM.2.2 x hx (linePacking_insert_of_no_conflict hM.2.1 hNo))

/-- Actual greedy insertion, with an arbitrary supplied enumeration. -/
noncomputable def greedyLinePack (π : ∀ i,T→P i) : List T→Finset T→Finset T
  | [], M => M
  | x::xs,M => by
      classical
      exact greedyLinePack π xs (if LinePacking π (insert x M) then insert x M else M)

omit [∀ i,DecidableEq (P i)] [∀ i,Fintype (P i)] in
private theorem greedy_invariant (π : ∀ i,T→P i) (xs : List T) (M : Finset T)
    (hM : LinePacking π M) :
    M⊆greedyLinePack π xs M ∧ greedyLinePack π xs M⊆M∪xs.toFinset ∧
      LinePacking π (greedyLinePack π xs M) ∧
      ∀ x∈xs, LinePacking π (insert x (greedyLinePack π xs M))→x∈greedyLinePack π xs M := by
  classical
  induction xs generalizing M with
  | nil => simp [greedyLinePack,hM]
  | cons x xs ih =>
    by_cases h : LinePacking π (insert x M)
    · obtain ⟨ha,hb,hc,hd⟩ := ih (insert x M) h
      simp only [greedyLinePack,ite_eq_left h,List.toFinset_cons]
      refine ⟨(Finset.subset_insert _ _).trans ha,hb.trans ?_,hc,?_⟩
      · intro y hy
        simp only [Finset.mem_union,Finset.mem_insert] at hy ⊢
        tauto
      · intro y hy hy'
        rcases List.mem_cons.mp hy with rfl|hy
        · exact ha (Finset.mem_insert_self _ _)
        · exact hd y hy hy'
    · obtain ⟨ha,hb,hc,hd⟩ := ih M hM
      simp only [greedyLinePack,ite_eq_right h,List.toFinset_cons]
      refine ⟨ha,hb.trans ?_,hc,?_⟩
      · intro y hy
        simp only [Finset.mem_union,Finset.mem_insert] at hy ⊢
        tauto
      · intro y hy hy'
        rcases List.mem_cons.mp hy with rfl|hy
        · have hin : insert y M⊆insert y (greedyLinePack π xs M) := by
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl|hy
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (ha hy)
          exact (h (hy'.mono hin)).elim
        · exact hd y hy hy'

omit [∀ i,DecidableEq (P i)] [∀ i,Fintype (P i)] in
theorem greedyLinePack_maximal (π : ∀ i,T→P i) (E : Finset T) :
    MaximalLinePacking π E (greedyLinePack π E.toList ∅) := by
  classical
  have hEmpty : LinePacking π (∅ : Finset T) := by
    intro i x hx
    simp at hx
  obtain ⟨_,hsub,hpack,hmax⟩ := greedy_invariant π E.toList ∅ hEmpty
  refine ⟨by simpa using hsub,hpack,?_⟩
  intro x hx
  exact hmax x (by simpa using hx)

/-- Squared Cauchy--Schwarz over all selected lines gives the same
constant as the source's per-direction square-root bound. -/
theorem maximalLinePacking_collision_bound (π : ∀ i,T→P i) (E M : Finset T)
    (μ : T→ℝ) (hμ : RequestMass E μ) (hh : 0<h)
    (hM : MaximalLinePacking π E M) (δ : ℝ)
    (hcoll : ∀ i,collisionProbability π E μ i≤δ) :
    1≤(h:ℝ)^2*(M.card:ℝ)*δ := by
  classical
  let K : Finset (Fin h × T) := Finset.univ ×ˢ M
  let L (z : Fin h × T) : ℝ := lineMass π E μ z.1 (π z.1 z.2)
  have hcover : 1≤∑ z∈K,L z := by
    rw [←hμ.2]
    calc
      _ ≤ ∑ x∈E,∑ z∈K,if π z.1 x=π z.1 z.2 then μ x else 0 := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨i,y,hy,he⟩ := maximalLinePacking_covers hM hh x hx
        have hk : (i,y)∈K := by simp [K,hy]
        have hle := Finset.single_le_sum (f:=fun z : Fin h × T=>if π z.1 x=π z.1 z.2 then μ x else 0)
          (fun z _=>ite_nonneg (hμ.1 x) (by norm_num)) hk
        simpa [he] using hle
      _ = ∑ z∈K,∑ x∈E,if π z.1 x=π z.1 z.2 then μ x else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro z _
        unfold L lineMass
        rw [Finset.sum_filter]
  have hrow (i : Fin h) : ∑ y∈M,(L (i,y))^2≤δ := by
    change ∑ y∈M,(lineMass π E μ i (π i y))^2≤δ
    rw [←Finset.sum_image (f:=fun p=>(lineMass π E μ i p)^2) (hM.2.1 i)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _=>sq_nonneg _)).trans
      (by rw [←collision_eq_line_squares];exact hcoll i)
  have hsq : ∑ z∈K,(L z)^2≤(h:ℝ)*δ := by
    change ∑ z∈Finset.univ ×ˢ M,(L z)^2≤_
    rw [Finset.sum_product]
    calc
      _ ≤ ∑ _ : Fin h,δ := Finset.sum_le_sum (fun i _=>hrow i)
      _ = _ := by simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq K L (fun _=> (1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul] at hcs
  have hcard : (K.card:ℝ)=(h:ℝ)*(M.card:ℝ) := by
    simp [K,Finset.card_product]
  change (∑ z∈K,L z)^2≤(∑ z∈K,(L z)^2)*(K.card:ℝ) at hcs
  have hone : 1≤(∑ z∈K,L z)^2 := by nlinarith
  calc
    1 ≤ (∑ z∈K,L z)^2 := hone
    _ ≤ (∑ z∈K,(L z)^2)*(K.card:ℝ) := hcs
    _ ≤ ((h:ℝ)*δ)*(K.card:ℝ) := mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)
    _ = _ := by rw [hcard];ring

theorem maximalLinePacking_thinning (π : ∀ i,T→P i) (E M : Finset T)
    (μ : T→ℝ) (hμ : RequestMass E μ) (hh : 0<h)
    (hM : MaximalLinePacking π E M) (V Δ : ℝ) (hV : 0<V) (hΔ : 1≤Δ)
    (hcoll : ∀ i,collisionProbability π E μ i≤Δ/V) :
    V/((h:ℝ)^2*Δ)≤(M.card:ℝ) := by
  have hbnd := maximalLinePacking_collision_bound π E M μ hμ hh hM (Δ/V) hcoll
  have hh' : 0<(h:ℝ) := by exact_mod_cast hh
  have hd : 0<(h:ℝ)^2*Δ := mul_pos (sq_pos_of_pos hh') (by linarith)
  apply (div_le_iff₀ hd).mpr
  have he : (h:ℝ)^2*(M.card:ℝ)*(Δ/V)=
      ((M.card:ℝ)*((h:ℝ)^2*Δ))/V := by ring
  rw [he] at hbnd
  have hv := (le_div_iff₀ hV).mp hbnd
  simpa using hv

/-- Actual maximal cardinality packing, including all feasible
subfamilies of the finite request. -/
noncomputable def linePackingNumber (π : ∀ i,T→P i) (E : Finset T) : ℕ := by
  classical
  exact ((E.powerset.filter (LinePacking π)).image Finset.card).sup id

omit [∀ i,DecidableEq (P i)] [∀ i,Fintype (P i)] in
theorem linePackingNumber_attained (π : ∀ i,T→P i) (E : Finset T) :
    ∃ M : Finset T,MaximalLinePacking π E M ∧ M.card=linePackingNumber π E := by
  classical
  let F := E.powerset.filter (LinePacking π)
  have hF : F.Nonempty := by
    refine ⟨∅,Finset.mem_filter.mpr ⟨by simp,?_⟩⟩
    intro i x hx
    simp at hx
  obtain ⟨M,hM,hmax⟩ := F.exists_max_image Finset.card hF
  have hsub : M⊆E := Finset.mem_powerset.mp (Finset.mem_filter.mp hM).1
  have hp : LinePacking π M := (Finset.mem_filter.mp hM).2
  have hm : MaximalLinePacking π E M := by
    refine ⟨hsub,hp,?_⟩
    intro x hx hpack
    by_contra hNot
    have hin : insert x M∈F := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hsub),hpack⟩
    have hle := hmax (insert x M) hin
    rw [Finset.card_insert_of_notMem hNot] at hle
    omega
  refine ⟨M,hm,le_antisymm ?_ ?_⟩
  · unfold linePackingNumber
    exact Finset.le_sup (f:=id) (s:=F.image Finset.card) (Finset.mem_image.mpr ⟨M,hM,rfl⟩)
  · unfold linePackingNumber
    apply Finset.sup_le
    intro k hk
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hk
    exact hmax S hS

omit [∀ i,Fintype (P i)] in
/-- Every genuine packing carries a uniform probability distribution,
with the exact probability of projection collision. -/
theorem uniformLinePacking_collision (π : ∀ i,T→P i) (E M : Finset T)
    (hsub : M⊆E) (hM : LinePacking π M) (hNE : M.Nonempty) :
    ∃ μ : T→ℝ,RequestMass E μ ∧ ∀ i,collisionProbability π E μ i=1/(M.card:ℝ) := by
  classical
  let μ (x : T) : ℝ := if x∈M then 1/(M.card:ℝ) else 0
  have hc : 0<(M.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hNE
  refine ⟨μ,⟨?_,?_⟩,?_⟩
  · intro x
    unfold μ
    split <;> positivity
  · have he : ∑ x∈M,μ x=∑ x∈E,μ x := Finset.sum_subset hsub (fun x _ hx=>by simp [μ,hx])
    rw [←he]
    have hsum : ∑ x∈M,μ x=∑ _x∈M,1/(M.card:ℝ) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [μ,hx]
    rw [hsum]
    simp [hc.ne']
  · intro i
    unfold collisionProbability
    have hinner (x : T) (hx : x∈E) :
        ∑ y∈E.filter (fun y=>π i x=π i y),μ x*μ y=
          if x∈M then (1/(M.card:ℝ))^2 else 0 := by
      by_cases hxM : x∈M
      · rw [ite_eq_left hxM]
        have hsingle : ∑ y∈E.filter (fun y=>π i x=π i y),μ x*μ y=μ x*μ x := by
          apply Finset.sum_eq_single x
          · intro y hy hyx
            have hn : y∉M := fun hyM=>hyx (hM i hyM hxM ((Finset.mem_filter.mp hy).2.symm))
            simp [μ,hn]
          · exact fun h=>False.elim (h (Finset.mem_filter.mpr ⟨hx,rfl⟩))
        rw [hsingle]
        simp [μ,hxM,pow_two]
      · simp [μ,hxM]
    rw [Finset.sum_congr rfl hinner]
    have he : ∑ x∈E,(if x∈M then (1/(M.card:ℝ))^2 else 0) =
        ∑ x∈M,(if x∈M then (1/(M.card:ℝ))^2 else 0) :=
      (Finset.sum_subset hsub (fun x _ hx=>by simp [hx])).symm
    rw [he]
    have hsum : ∑ x∈M,(if x∈M then (1/(M.card:ℝ))^2 else 0) =
        ∑ _x∈M,(1/(M.card:ℝ))^2 := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [hx]
    rw [hsum]
    simp only [Finset.sum_const,nsmul_eq_mul]
    field_simp [hc.ne']

theorem linePackingNumber_spread_bound (π : ∀ i,T→P i) (E : Finset T)
    (μ : T→ℝ) (hμ : RequestMass E μ) (hh : 0<h) (V Δ : ℝ)
    (hV : 0<V) (hΔ : 1≤Δ) (hc : ∀ i,collisionProbability π E μ i≤Δ/V) :
    V/((h:ℝ)^2*Δ)≤(linePackingNumber π E:ℝ) := by
  obtain ⟨M,hM,he⟩ := linePackingNumber_attained π E
  rw [←he]
  exact maximalLinePacking_thinning π E M μ hμ hh hM V Δ hV hΔ hc

omit [∀ i,Fintype (P i)] in
theorem linePackingNumber_uniform_spread (π : ∀ i,T→P i) (E : Finset T)
    (hE : E.Nonempty) (hh : 0<h) :
    ∃ μ : T→ℝ,RequestMass E μ ∧
      ∀ i,collisionProbability π E μ i=1/(linePackingNumber π E:ℝ) := by
  obtain ⟨M,hM,he⟩ := linePackingNumber_attained π E
  obtain ⟨x,hx⟩ := show E.Nonempty from hE
  obtain ⟨_,y,hy,_⟩ := maximalLinePacking_covers hM hh x hx
  obtain ⟨μ,hμ,hc⟩ := uniformLinePacking_collision π E M hM.1 hM.2.1 ⟨y,hy⟩
  exact ⟨μ,hμ,fun i=>by rw [hc i,he]⟩

theorem greedyLinePack_fixed_factor (π : ∀ i,T→P i) (E : Finset T)
    (hE : E.Nonempty) (hh : 0<h) :
    (linePackingNumber π E:ℝ)/(h:ℝ)^2≤(greedyLinePack π E.toList ∅).card := by
  obtain ⟨M,hM,he⟩ := linePackingNumber_attained π E
  obtain ⟨x,hx⟩ := show E.Nonempty from hE
  obtain ⟨_,y,hy,_⟩ := maximalLinePacking_covers hM hh x hx
  have hv : 0<(linePackingNumber π E:ℝ) := by
    rw [←he]
    exact_mod_cast Finset.card_pos.mpr (show M.Nonempty from ⟨y,hy⟩)
  obtain ⟨μ,hμ,hc⟩ := linePackingNumber_uniform_spread π E hE hh
  have h := maximalLinePacking_thinning π E _ μ hμ hh (greedyLinePack_maximal π E)
    (linePackingNumber π E:ℝ) 1 hv le_rfl (fun i=>(hc i).le)
  simpa using h

/-- With actual coordinate deletion, line packing says precisely
that two distinct tuples differ in at least two axes. -/
theorem linePacking_delete_iff {α : Fin h→Type u}
    (M : Finset (∀ i,α i)) :
    LinePacking (fun i=>deleteCoordinate (α:=α) i) M ↔
      ∀ x∈M,∀ y∈M,x≠y→∃ i j : Fin h,i≠j ∧ x i≠y i ∧ x j≠y j := by
  classical
  constructor
  · intro hM x hx y hy hxy
    have hd : ∃ i,x i≠y i := by
      by_contra! hn
      exact hxy (funext hn)
    obtain ⟨i,hi⟩ := hd
    have hdel : deleteCoordinate i x≠deleteCoordinate i y :=
      fun he=>hxy (hM i hx hy he)
    have hdiff : ∃ j : {j : Fin h // j≠i}, x j.val≠y j.val := by
      by_contra! hn
      exact hdel (funext hn)
    obtain ⟨j,hj⟩ := hdiff
    exact ⟨i,j.val,j.property.symm,hi,hj⟩
  · intro hM i x hx y hy he
    by_contra hn
    obtain ⟨j,k,hjk,hj,hk⟩ := hM x hx y hy hn
    by_cases hj' : j=i
    · exact hk (congrFun he ⟨k,by intro heq;exact hjk (hj'.trans heq.symm)⟩)
    · exact hj (congrFun he ⟨j,hj'⟩)

end SharpSparseBases
