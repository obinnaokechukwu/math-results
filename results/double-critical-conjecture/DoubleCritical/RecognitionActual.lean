module

public import DoubleCritical.SampleAvoidanceBridge
public import DoubleCritical.IndependentExposure
public import DoubleCritical.SequentialExposure

/-! # Literal full-sample recognition bound (10).

Expose the full palette permutations, all local permutations of the chosen
phase, all other-phase local permutations of the anchor's block, and the
irrelevant independent type bits. The remaining local permutations are a
Cartesian product indexed by the other blocks and other phases. A block has
at most one occupant of the chosen bin. A match with the anchor tests one
specified ordinary position against at most one specified name in a fresh
local permutation. If that occupant or name is absent we may enlarge the
test by an arbitrary ordinary position; its one-position bound is unchanged.
No conditional probability or prior good-event hypothesis is assumed.
-/

@[expose] public section

namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.FiniteExposure
open scoped BigOperators
noncomputable section

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h)

local notation "K" => Block E m
local notation "P" => Phases K d
local notation "V" => Vertices K d
local notation "p" => (3^(d-1))
local notation "B" => BinName p
local notation "Ω" => PhaseSamples A

/-- The literal successful-phase union in an arbitrary finite dependent
permutation experiment. Keeping the finite event construction abstract
avoids unfolding the concrete geometry during elaboration. -/
def recognitionActualBlockEvent {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)]
    (f : ∀ j, Fin 1 ↪ X j) (U : ∀ j, Finset (X j)) :
    Finset (∀ j, Equiv.Perm (X j)) := by
  classical
  exact (Finset.univ : Finset J).biUnion
    (fun j => selected (fun t => permLanding (f t) (U t)) {j})

theorem recognitionActualBlockEventMem {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)]
    (f : ∀ j, Fin 1 ↪ X j) (U : ∀ j, Finset (X j))
    (w : ∀ j, Equiv.Perm (X j)) (j : J)
    (h : w j (f j 0) ∈ U j) :
    w ∈ recognitionActualBlockEvent f U := by
  classical
  unfold recognitionActualBlockEvent
  refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,?_⟩
  apply (mem_selected _ _ _).mpr
  intro t ht
  have he : t=j := Finset.mem_singleton.mp ht
  subst t
  simp only [permLanding,Finset.mem_filter,Finset.mem_univ,true_and]
  intro i
  have hi : i=0 := Subsingleton.elim i 0
  simpa only [hi] using h

/-- Membership in the exact full product event, regardless of the
decision procedure used to count successful coordinates. -/
theorem recognitionActualMemAtLeast {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)]
    (S : ∀ j, Finset (X j)) (k : ℕ) (w : ∀ j, X j)
    (dc : DecidablePred (fun j => w j ∈ S j)) :
    w ∈ atLeast S k ↔
      k ≤ (@Finset.filter J (fun j => w j ∈ S j) dc Finset.univ).card := by
  classical
  simp only [atLeast,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    apply h.trans_eq
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  · intro h
    apply h.trans_eq
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]

open scoped Classical in
/-- The canonical estimate, in a context containing only the original
coordinate Fintypes and no competing explicit family/product Fintypes. -/
theorem recognitionActualCanonicalCount {J L : Type*}
    [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    {X : J → L → Type*} [∀ j l, Fintype (X j l)]
    (f : ∀ j l, Fin 1 ↪ X j l) (U : ∀ j l, Finset (X j l))
    (denom jBound lBound : ℕ)
    (hdenom : ∀ j l, denom ≤ Fintype.card (X j l))
    (hU : ∀ j l, (U j l).card ≤ 1)
    (hJ : Fintype.card J ≤ jBound) (hL : Fintype.card L ≤ lBound) :
    (atLeast (fun j => recognitionActualBlockEvent (f j) (U j)) 32).card * denom^32 ≤
      Fintype.card (∀ j l, Equiv.Perm (X j l)) * (jBound*lBound)^32 := by
  classical
  have hb := @recognition32_conditioned J L ‹Fintype J› ‹DecidableEq J›
    ‹Fintype L› ‹DecidableEq L› X ‹∀ j l, Fintype (X j l)› f U denom hdenom hU
  change (atLeast (fun j => recognitionActualBlockEvent (f j) (U j)) 32).card*denom^32 ≤
    Fintype.card (∀ j l, Equiv.Perm (X j l)) *
      (Fintype.card J*Fintype.card L)^32 at hb
  exact hb.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul hJ hL) 32))

/-- Changing complete enumeration instances cannot change a finite
at-least event or its denominator. No nested permutation type is
unfolded in this abstract transport. -/
theorem recognitionActualTransportCount {J : Type*} [Fintype J] [DecidableEq J]
    {Y : J → Type*}
    (f₁ f₂ : ∀ j, Fintype (Y j)) (r₁ r₂ : Fintype (∀ j, Y j))
    (S : ∀ j, Finset (Y j)) (k denom budget : ℕ)
    (h : (@atLeast J _ _ Y f₂ S k).card*denom ≤
      @Fintype.card (∀ j, Y j) r₂*budget) :
    (@atLeast J _ _ Y f₁ S k).card*denom ≤
      @Fintype.card (∀ j, Y j) r₁*budget := by
  have hf : f₁=f₂ := funext (fun j => Subsingleton.elim _ _)
  have hr : @Fintype.card (∀ j, Y j) r₂ = @Fintype.card (∀ j, Y j) r₁ :=
    @Fintype.card_congr _ _ r₂ r₁ (Equiv.refl _)
  calc
    _ = (@atLeast J _ _ Y f₂ S k).card*denom :=
      congrArg (fun ff => (@atLeast J _ _ Y ff S k).card*denom) hf
    _ ≤ _ := h
    _ = _ := congrArg (fun n : ℕ => n*budget) hr

/-- Package the canonical estimate with its complete finite-enumeration
witnesses. The caller transports from these rigid witnesses to its own
complete instances, without comparing two nested enumeration terms. -/
theorem recognitionActualFreshCount {J L : Type*}
    [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    {X : J → L → Type*} [∀ j l, Fintype (X j l)]
    (f : ∀ j l, Fin 1 ↪ X j l) (U : ∀ j l, Finset (X j l))
    (denom jBound lBound : ℕ)
    (hdenom : ∀ j l, denom ≤ Fintype.card (X j l))
    (hU : ∀ j l, (U j l).card ≤ 1)
    (hJ : Fintype.card J ≤ jBound) (hL : Fintype.card L ≤ lBound) :
    ∃ familyF : ∀ j, Fintype (∀ l, Equiv.Perm (X j l)),
      ∃ freshF : Fintype (∀ j l, Equiv.Perm (X j l)),
        (@atLeast J ‹Fintype J› ‹DecidableEq J›
          (fun j => ∀ l, Equiv.Perm (X j l)) familyF
          (fun j => @recognitionActualBlockEvent L ‹Fintype L› ‹DecidableEq L›
            (X j) (fun l => ‹∀ j l, Fintype (X j l)› j l) (f j) (U j)) 32).card * denom^32 ≤
          @Fintype.card (∀ j l, Equiv.Perm (X j l)) freshF * (jBound*lBound)^32 := by
  have hb := @recognitionActualCanonicalCount J L ‹Fintype J› ‹DecidableEq J›
    ‹Fintype L› ‹DecidableEq L› X ‹∀ j l, Fintype (X j l)›
    f U denom jBound lBound hdenom hU hJ hL
  exact ⟨_,_,hb⟩

/-- Sum over all exposed coordinates of an arbitrary complete split.
The dummy completion establishes finiteness of the frozen type only;
the counted histories range over its whole universe. -/
theorem recognitionActualHistoryCount {O H R : Type*} [Fintype O] [Fintype R]
    (split : O ≃ H × R) (dummy : R) (bad : Finset O)
    (next : H → Finset R) (denom budget : ℕ)
    (hsub : ∀ w ∈ bad, (split w).2 ∈ next (split w).1)
    (hcount : ∀ a, (next a).card*denom ≤ Fintype.card R*budget) :
    bad.card*denom ≤ Fintype.card O*budget := by
  classical
  let frozenF : Fintype H := Fintype.ofInjective (fun a => split.symm (a,dummy))
    (fun a b he => congrArg Prod.fst (split.symm.injective he))
  let histories : Finset H := @Finset.univ H frozenF
  let X := extendHistories histories next
  have hs : bad ⊆ X.image split.symm := by
    intro w hw
    refine Finset.mem_image.mpr ⟨split w,?_,split.left_inv w⟩
    change split w ∈ histories.biUnion (fun a => (next a).image (fun r => (a,r)))
    exact Finset.mem_biUnion.mpr ⟨(split w).1,Finset.mem_univ _,
      Finset.mem_image.mpr ⟨(split w).2,hsub w hw,Prod.eta _⟩⟩
  have hb := extend_history_count histories next denom budget (fun a _ => hcount a)
  have hprod : histories.card * Fintype.card R = Fintype.card O := by
    let productF : Fintype (H × R) := @instFintypeProd H R frozenF inferInstance
    calc
      _ = @Fintype.card H frozenF * Fintype.card R := congrArg
        (fun n : ℕ => n * Fintype.card R) Finset.card_univ
      _ = @Fintype.card (H × R) productF := (@Fintype.card_prod H R frozenF inferInstance).symm
      _ = _ := @Fintype.card_congr _ _ productF inferInstance split.symm
  calc
    _ ≤ (X.image split.symm).card*denom := Nat.mul_le_mul_right _ (Finset.card_le_card hs)
    _ ≤ X.card*denom := Nat.mul_le_mul_right _ Finset.card_image_le
    _ ≤ histories.card*Fintype.card R*budget := hb
    _ = _ := congrArg (fun n : ℕ => n*budget) hprod

abbrev RecOtherBlock (v : V) := {b : K // b ≠ v.1}
abbrev RecOtherPhase (π : P) := {ρ : P // ρ ≠ π}

/-- Exposed coordinates: palettes, whole chosen phase, remaining anchor
block, and type bits. The anchor in the chosen phase is not counted twice. -/
abbrev RecFrozen (π : P) (v : V) :=
  GroupSamples E m d ×
    (∀ b : K, Equiv.Perm (ordinarySet A π b)) ×
    (∀ ρ : RecOtherPhase π, Equiv.Perm (ordinarySet A ρ.val v.1)) ×
    TypeSamples E m

abbrev RecFresh (π : P) (v : V) :=
  ∀ b : RecOtherBlock v, ∀ ρ : RecOtherPhase π,
    Equiv.Perm (ordinarySet A ρ.val b.val)

/-- Complete finite enumeration of the other phases. No conditional
restriction of the experiment is made. -/
noncomputable local instance recognitionActualOtherPhaseFintype (π : P) :
    Fintype (RecOtherPhase π) := by
  classical
  exact @Subtype.fintype P (fun ρ => ρ ≠ π) (Classical.decPred _) inferInstance

/-- Canonical full dependent product of the ordinary permutation spaces,
using the same Pi and Equiv constructors as the admitted sample space. -/
noncomputable local instance recognitionActualPhaseFamilyFintype (π : P) (v : V)
    (k : RecOtherBlock v) :
    Fintype (∀ ρ : RecOtherPhase π, Equiv.Perm (ordinarySet A ρ.val k.val)) := by
  classical
  exact @Pi.instFintype (RecOtherPhase π)
    (fun ρ => Equiv.Perm (ordinarySet A ρ.val k.val))
    inferInstance (recognitionActualOtherPhaseFintype π)
    (fun ρ => @Equiv.instFintype (ordinarySet A ρ.val k.val) (ordinarySet A ρ.val k.val)
      inferInstance inferInstance (Finset.fintypeCoeSort _) (Finset.fintypeCoeSort _))

noncomputable local instance recognitionActualFreshFintype (π : P) (v : V) :
    Fintype (RecFresh A π v) := by
  classical
  exact @Pi.instFintype (RecOtherBlock v)
    (fun k => ∀ ρ : RecOtherPhase π, Equiv.Perm (ordinarySet A ρ.val k.val))
    inferInstance inferInstance (fun k => recognitionActualPhaseFamilyFintype A π v k)

def recMergeLocal (π : P) (v : V) (a : RecFrozen A π v)
    (r : RecFresh A π v) (ρ : P) (b : K) :
    Equiv.Perm (ordinarySet A ρ b) :=
  if hρ : ρ = π then hρ.symm ▸ a.2.1 b
  else if hb : b = v.1 then hb.symm ▸ a.2.2.1 ⟨ρ,hρ⟩
  else r ⟨b,hb⟩ ⟨ρ,hρ⟩

def recMerge (π : P) (v : V) (a : RecFrozen A π v)
    (r : RecFresh A π v) : Ω :=
  (a.1, recMergeLocal A π v a r, a.2.2.2)

omit [Field E] [Fintype E] in
@[simp] theorem rec_merge_pi (π : P) (v : V) (a : RecFrozen A π v)
    (r : RecFresh A π v) (b : K) :
    (recMerge A π v a r).2.1 π b = a.2.1 b := by
  simp [recMerge,recMergeLocal]

omit [Field E] [Fintype E] in
@[simp] theorem rec_merge_anchor (π : P) (v : V) (a : RecFrozen A π v)
    (r : RecFresh A π v) (ρ : RecOtherPhase π) :
    (recMerge A π v a r).2.1 ρ.val v.1 = a.2.2.1 ρ := by
  simp [recMerge,recMergeLocal,ρ.property]

omit [Field E] [Fintype E] in
@[simp] theorem rec_merge_fresh (π : P) (v : V) (a : RecFrozen A π v)
    (r : RecFresh A π v) (b : RecOtherBlock v) (ρ : RecOtherPhase π) :
    (recMerge A π v a r).2.1 ρ.val b.val = r b ρ := by
  simp [recMerge,recMergeLocal,b.property,ρ.property]

/-- Literal bijection, not an assumption that conditional sampling is
uniform. Every original sample occurs once in the exposed/fresh product. -/
def recognitionSplit (π : P) (v : V) :
    Ω ≃ RecFrozen A π v × RecFresh A π v where
  toFun ω := ((ω.1,ω.2.1 π,fun ρ => ω.2.1 ρ.val v.1,ω.2.2),
    fun b ρ => ω.2.1 ρ.val b.val)
  invFun ar := recMerge A π v ar.1 ar.2
  left_inv ω := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext ρ b
        by_cases hρ : ρ = π
        · subst ρ
          simp [recMerge,recMergeLocal]
        · by_cases hb : b = v.1
          · subst b
            simp [recMerge,recMergeLocal,hρ]
          · simp [recMerge,recMergeLocal,hρ,hb]
      · rfl
  right_inv ar := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · funext b
          exact rec_merge_pi A π v ar.1 ar.2 b
        · apply Prod.ext
          · funext ρ
            exact rec_merge_anchor A π v ar.1 ar.2 ρ
          · rfl
    · funext b ρ
      exact rec_merge_fresh A π v ar.1 ar.2 b ρ

/-- A convenient dummy completion; the observations in the frozen
coordinates do not depend on which completion is chosen. -/
def recFrozenSample (π : P) (v : V) (a : RecFrozen A π v) : Ω :=
  recMerge A π v a (fun _ _ => Equiv.refl _)

variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

/-- Expanding the bin definition records precisely which single local
permutation can change a vertex's name. -/
theorem recognition_bin_formula (ω : Ω) (ρ : P) (n : B) (x : V) :
    x∈(sampleGraph A hc hroom hd G hclique ω).bin ρ n ↔
      ∃ a : ordinarySet A ρ x.1,a.val=x.2 ∧
        (baseBijections A hc hroom hd ω.1 ρ x.1
          (ω.2.1 ρ x.1 a)).val=n := by
  change x∈packedBin A (permutedPalettes hc hroom ω.1)
      (chosenBijections A hc hroom hd ω) ρ n ↔ _
  exact mem_packedBin A (permutedPalettes hc hroom ω.1)
    (chosenBijections A hc hroom hd ω) ρ n x

theorem rec_frozen_pi_bin (π : P) (v : V) (a : RecFrozen A π v)
    (r : RecFresh A π v) (n : B) (x : V) :
    x∈(sampleGraph A hc hroom hd G hclique (recMerge A π v a r)).bin π n ↔
    x∈(sampleGraph A hc hroom hd G hclique (recFrozenSample A π v a)).bin π n := by
  simp only [recognition_bin_formula,recFrozenSample,rec_merge_pi]; rfl

theorem rec_frozen_anchor_bin (π : P) (v : V) (a : RecFrozen A π v)
    (r : RecFresh A π v) (ρ : RecOtherPhase π) (n : B) :
    v∈(sampleGraph A hc hroom hd G hclique (recMerge A π v a r)).bin ρ.val n ↔
    v∈(sampleGraph A hc hroom hd G hclique (recFrozenSample A π v a)).bin ρ.val n := by
  simp only [recognition_bin_formula,recFrozenSample,rec_merge_anchor]; rfl

omit [Field E] [Fintype E] in
include hd in
theorem rec_ordinary_card_lower (ρ : P) (k : K) :
    2*p ≤ Fintype.card (ordinarySet A ρ k) := by
  classical
  rw [Fintype.card_coe,ordinary_card A hd]
  by_cases hk:k=ρ.1
  · rw [ite_eq_left hk]
  · rw [ite_eq_right hk]
    omega

omit [Field E] [Fintype E] in
include hd in
theorem rec_ordinary_nonempty (ρ : P) (k : K) :
    Nonempty (ordinarySet A ρ k) := by
  apply Fintype.card_pos_iff.mp
  have hp : 0<p := Nat.pow_pos (by decide)
  exact (by omega : 0<2*p).trans_le (rec_ordinary_card_lower A hd ρ k)

/-- If the frozen bin occupant is ordinary in the tested phase, use that
position; otherwise choose a dummy ordinary position. It merely enlarges
the test in configurations where a real match is impossible. -/
def recPosition (π : P) (v : V) (a : RecFrozen A π v) (n : B)
    (k : RecOtherBlock v) (ρ : RecOtherPhase π) :
    Fin 1 ↪ ordinarySet A ρ.val k.val := by
  classical
  exact ⟨fun _ =>
    if hx : ∃ x : ordinarySet A ρ.val k.val,
        (k.val,x.val)∈(sampleGraph A hc hroom hd G hclique
          (recFrozenSample A π v a)).bin π n then Classical.choose hx
    else Classical.choice (rec_ordinary_nonempty A hd ρ.val k.val),
    fun i j _ => Subsingleton.elim i j⟩

theorem rec_position_eq (π : P) (v : V) (a : RecFrozen A π v) (n : B)
    (k : RecOtherBlock v) (ρ : RecOtherPhase π)
    (x : ordinarySet A ρ.val k.val)
    (hx : (k.val,x.val)∈(sampleGraph A hc hroom hd G hclique
      (recFrozenSample A π v a)).bin π n) :
    recPosition A hc hroom hd G hclique π v a n k ρ 0=x := by
  classical
  let D := sampleGraph A hc hroom hd G hclique (recFrozenSample A π v a)
  have hh : ∃ y : ordinarySet A ρ.val k.val,(k.val,y.val)∈D.bin π n := ⟨x,hx⟩
  have he := D.binAtMostOnePerBlock π n _ _ (Classical.choose_spec hh) hx (by rfl)
  apply Subtype.ext
  change (if h' : ∃ y : ordinarySet A ρ.val k.val,
      (k.val,y.val)∈D.bin π n then Classical.choose h'
      else Classical.choice (rec_ordinary_nonempty A hd ρ.val k.val)).val = x.val
  rw [dite_eq_left hh]
  exact congrArg Prod.snd he

/-- The target set in the fresh permutation's ordinary domain. Its image
under the fixed base bijection must equal an observed anchor name, which
is unique because bins of each phase are disjoint. -/
def recTarget (π : P) (v : V) (a : RecFrozen A π v)
    (k : RecOtherBlock v) (ρ : RecOtherPhase π) :
    Finset (ordinarySet A ρ.val k.val) := by
  classical
  exact Finset.univ.filter (fun x => ∃ n : B,
    v∈(sampleGraph A hc hroom hd G hclique
      (recFrozenSample A π v a)).bin ρ.val n ∧
    (baseBijections A hc hroom hd a.1 ρ.val k.val x).val=n)

theorem rec_target_card (π : P) (v : V) (a : RecFrozen A π v)
    (k : RecOtherBlock v) (ρ : RecOtherPhase π) :
    (recTarget A hc hroom hd G hclique π v a k ρ).card≤1 := by
  classical
  let D := sampleGraph A hc hroom hd G hclique (recFrozenSample A π v a)
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨n,hvn,hxn⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨n',hvn',hyn⟩ := (Finset.mem_filter.mp hy).2
  have he : n=n' := by
    by_contra hn
    exact Finset.disjoint_left.mp (D.binsDisjoint ρ.val n n' hn) hvn hvn'
  exact (baseBijections A hc hroom hd a.1 ρ.val k.val).injective
    (Subtype.ext (hxn.trans (he.trans hyn.symm)))

/-- One tested block succeeds if at least one fresh phase name test succeeds. -/
def recBlockSuccess (π : P) (v : V) (a : RecFrozen A π v) (n : B)
    (k : RecOtherBlock v) :
    Finset (∀ ρ : RecOtherPhase π, Equiv.Perm (ordinarySet A ρ.val k.val)) := by
  classical
  exact recognitionActualBlockEvent
    (recPosition A hc hroom hd G hclique π v a n k)
    (recTarget A hc hroom hd G hclique π v a k)

/-- An actual member of the manuscript's match set forces success in
its own fresh-block test. Each match has a different block from v. -/
theorem rec_match_mem_success (π : P) (v : V) (a : RecFrozen A π v)
    (r : RecFresh A π v) (n : B) (u : V)
    (hu : u∈(sampleGraph A hc hroom hd G hclique
      (recMerge A π v a r)).matches π n v) :
    ∃ hk : u.1≠v.1,
      r ⟨u.1,hk⟩∈recBlockSuccess A hc hroom hd G hclique π v a n ⟨u.1,hk⟩ := by
  classical
  let D := sampleGraph A hc hroom hd G hclique (recMerge A π v a r)
  change u∈D.matches π n v at hu
  have hm : u∈D.bin π n ∧ D.block u≠D.block v ∧ D.sharesOtherPhase π v u := by
    simpa only [PhaseData.matches,Finset.mem_filter] using hu
  obtain ⟨hk,ρ,hρ,c,hvc,huc⟩ := hm.2
  change u.1≠v.1 at hk
  let k : RecOtherBlock v := ⟨u.1,hk⟩
  let ρ' : RecOtherPhase π := ⟨ρ,hρ⟩
  obtain ⟨x,hx,hxn⟩ := (recognition_bin_formula A hc hroom hd G hclique
    (recMerge A π v a r) ρ c u).mp huc
  have huf := (rec_frozen_pi_bin A hc hroom hd G hclique π v a r n u).mp hm.1
  have hxf : (k.val,x.val)∈(sampleGraph A hc hroom hd G hclique
      (recFrozenSample A π v a)).bin π n := by
    have he : (k.val,x.val)=u := Prod.ext rfl hx
    exact he.symm ▸ huf
  have hxpos := rec_position_eq A hc hroom hd G hclique π v a n k ρ' x hxf
  have hvcf := (rec_frozen_anchor_bin A hc hroom hd G hclique π v a r ρ' c).mp hvc
  have hxn' : (baseBijections A hc hroom hd a.1 ρ'.val k.val (r k ρ' x)).val=c := by
    change (baseBijections A hc hroom hd a.1 ρ'.val k.val
      ((recMerge A π v a r).2.1 ρ'.val k.val x)).val=c at hxn
    rwa [rec_merge_fresh A π v a r k ρ'] at hxn
  refine ⟨hk,?_⟩
  unfold recBlockSuccess
  apply recognitionActualBlockEventMem _ _ (r k) ρ'
  rw [hxpos]
  simp only [recTarget,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨c,hvcf,hxn'⟩

/-- One occupant per block converts 32 actual matched vertices into 32
distinct successful fresh-block coordinates. -/
theorem rec_matches_card_le_success (π : P) (v : V) (a : RecFrozen A π v)
    (r : RecFresh A π v) (n : B) :
    ((sampleGraph A hc hroom hd G hclique
      (recMerge A π v a r)).matches π n v).card≤
      ((Finset.univ : Finset (RecOtherBlock v)).filter
        (fun k => r k∈recBlockSuccess A hc hroom hd G hclique π v a n k)).card := by
  classical
  let D := sampleGraph A hc hroom hd G hclique (recMerge A π v a r)
  let S := D.matches π n v
  have hmatch (x : S) : x.val∈D.bin π n ∧ D.block x.val≠D.block v ∧
      D.sharesOtherPhase π v x.val := by
    simpa only [S,PhaseData.matches,Finset.mem_filter] using x.property
  let f : S ↪ RecOtherBlock v :=
    ⟨fun x => ⟨x.val.1, (hmatch x).2.1⟩, by
      intro x y he
      apply Subtype.ext
      exact D.binAtMostOnePerBlock π n _ _
        (hmatch x).1 (hmatch y).1
        (congrArg Subtype.val he)⟩
  have hs : (Finset.univ : Finset S).map f ⊆ (Finset.univ : Finset (RecOtherBlock v)).filter
      (fun k => r k∈recBlockSuccess A hc hroom hd G hclique π v a n k) := by
    intro k hk
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hk
    obtain ⟨hx,hgood⟩ := rec_match_mem_success A hc hroom hd G hclique π v a r n x.val x.property
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgood⟩
  have hcard := Finset.card_le_card hs
  rwa [Finset.card_map,Finset.card_univ,Fintype.card_coe] at hcard

/-- Conditional cardinal bound from the admitted independent-coordinate
estimate, on the exact remaining coordinates of the actual experiment. -/
theorem rec_fresh_bad_count (π : P) (v : V) (a : RecFrozen A π v) (n : B) :
    (atLeast (recBlockSuccess A hc hroom hd G hclique π v a n) 32).card*(2*p)^32 ≤
      Fintype.card (RecFresh A π v)*(Fintype.card K*Fintype.card P)^32 := by
  classical
  have hk : Fintype.card (RecOtherBlock v)≤Fintype.card K :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hρ : Fintype.card (RecOtherPhase π)≤Fintype.card P :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  let blockF : Fintype (RecOtherBlock v) := inferInstance
  let blockDE : DecidableEq (RecOtherBlock v) := inferInstance
  let phaseF : Fintype (RecOtherPhase π) := recognitionActualOtherPhaseFintype π
  let phaseDE : DecidableEq (RecOtherPhase π) := inferInstance
  let ordinaryF : ∀ k : RecOtherBlock v, ∀ ρ : RecOtherPhase π,
      Fintype (ordinarySet A ρ.val k.val) := fun _ _ => Finset.fintypeCoeSort _
  obtain ⟨qF,rF,hb⟩ := @recognitionActualFreshCount (RecOtherBlock v) (RecOtherPhase π)
    blockF blockDE phaseF phaseDE (fun k ρ => ordinarySet A ρ.val k.val) ordinaryF
    (recPosition A hc hroom hd G hclique π v a n)
    (recTarget A hc hroom hd G hclique π v a)
    (2*p) (Fintype.card K) (Fintype.card P)
    (fun k ρ => rec_ordinary_card_lower A hd ρ.val k.val)
    (fun k ρ => rec_target_card A hc hroom hd G hclique π v a k ρ) hk hρ
  exact @recognitionActualTransportCount (RecOtherBlock v) blockF blockDE
    (fun k => ∀ ρ : RecOtherPhase π, Equiv.Perm (ordinarySet A ρ.val k.val))
    (fun k => recognitionActualPhaseFamilyFintype A π v k) qF
    (recognitionActualFreshFintype A π v) rF
    (recBlockSuccess A hc hroom hd G hclique π v a n) 32
    ((2*p)^32) ((Fintype.card K*Fintype.card P)^32) hb

def recFixedBad (π : P) (n : B) (v : V) : Finset Ω := by
  classical
  exact Finset.univ.filter (fun ω=>32≤((sampleGraph A hc hroom hd G hclique ω).matches π n v).card)

/-- Count actual bad samples for one fixed bin and anchor, by summing
over all frozen coordinates without assuming success of any other event. -/
theorem rec_fixed_bad_count (π : P) (n : B) (v : V) :
    (recFixedBad A hc hroom hd G hclique π n v).card*(2*p)^32 ≤
      Fintype.card Ω*(Fintype.card K*Fintype.card P)^32 := by
  classical
  let next : RecFrozen A π v → Finset (RecFresh A π v) :=
    fun a => atLeast (recBlockSuccess A hc hroom hd G hclique π v a n) 32
  refine recognitionActualHistoryCount (recognitionSplit A π v)
    (fun _ _ => Equiv.refl _) (recFixedBad A hc hroom hd G hclique π n v)
    next ((2*p)^32) ((Fintype.card K*Fintype.card P)^32) ?_ ?_
  · intro ω hω
    let z := recognitionSplit A π v ω
    change z.2 ∈ next z.1
    have hz : recMerge A π v z.1 z.2=ω := (recognitionSplit A π v).left_inv ω
    have hb : 32≤((sampleGraph A hc hroom hd G hclique ω).matches π n v).card := by
      simpa only [recFixedBad,Finset.mem_filter,Finset.mem_univ,true_and] using hω
    have hcount := rec_matches_card_le_success A hc hroom hd G hclique π v z.1 z.2 n
    have hcount' : 32≤((Finset.univ : Finset (RecOtherBlock v)).filter
      (fun k => z.2 k∈recBlockSuccess A hc hroom hd G hclique π v z.1 n k)).card := by
      apply le_trans hb
      simpa only [hz] using hcount
    change z.2 ∈ atLeast (recBlockSuccess A hc hroom hd G hclique π v z.1 n) 32
    exact (recognitionActualMemAtLeast _ 32 z.2 inferInstance).mpr hcount'
  · intro a
    exact rec_fresh_bad_count A hc hroom hd G hclique π v a n

/-- Literal bad event 1 in the full sample. This is the cross-multiplied
version of manuscript (10), with n=|V|, s=|B|, m_total=|K| and P=|P|. -/
theorem actual_bad_recognition_count :
    (badSets hc hroom A hd G hclique 1).card*(2*p)^32 ≤
      Fintype.card Ω*(Fintype.card V*Fintype.card B*Fintype.card P*
        (Fintype.card K*Fintype.card P)^32) := by
  classical
  let I : Finset (P×B×V) := Finset.univ
  let events : P×B×V→Finset Ω :=
    fun z=>recFixedBad A hc hroom hd G hclique z.1 z.2.1 z.2.2
  have hs : badSets hc hroom A hd G hclique 1⊆I.biUnion events := by
    intro ω hω
    have hb : (sampleGraph A hc hroom hd G hclique ω).BadRecognition32 := by
      change ω∈Finset.univ.filter (badEvent hc hroom A hd G hclique 1) at hω
      simpa [badEvent] using (Finset.mem_filter.mp hω).2
    obtain ⟨π,n,v,hv⟩ := hb
    exact Finset.mem_biUnion.mpr ⟨(π,n,v),Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  have hU := union_ratio I events ((2*p)^32) ((Fintype.card K*Fintype.card P)^32)
    (fun z _=>rec_fixed_bad_count A hc hroom hd G hclique z.1 z.2.1 z.2.2)
  calc
    _ ≤ (I.biUnion events).card*(2*p)^32 := Nat.mul_le_mul_right _ (Finset.card_le_card hs)
    _ ≤ _ := hU
    _ = _ := by simp only [I,Finset.card_univ,Fintype.card_prod]; ac_rfl

/-- Separate arithmetic transfer: the antecedent is precisely bound
(10)'s explicit numerical inequality, not an event bound. -/
theorem actual_bad_recognition_small
    (hnum : 16*Fintype.card V*Fintype.card B*Fintype.card P*
      (Fintype.card K*Fintype.card P)^32≤(2*p)^32) :
    16*(badSets hc hroom A hd G hclique 1).card≤Fintype.card Ω := by
  have hp : 0<p := Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_right (c:=(2*p)^32) _ (Nat.pow_pos (by omega))
  calc
    _ = 16*((badSets hc hroom A hd G hclique 1).card*(2*p)^32) := by rw [Nat.mul_assoc]
    _ ≤ 16*(Fintype.card Ω*(Fintype.card V*Fintype.card B*Fintype.card P*
        (Fintype.card K*Fintype.card P)^32)) :=
      Nat.mul_le_mul_left _ (actual_bad_recognition_count A hc hroom hd G hclique)
    _ = Fintype.card Ω*(16*Fintype.card V*Fintype.card B*Fintype.card P*
        (Fintype.card K*Fintype.card P)^32) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hnum

end
end DoubleCritical.SpecialForms
