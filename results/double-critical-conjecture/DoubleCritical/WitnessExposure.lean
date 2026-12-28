module

public import DoubleCritical.IndependentExposure
public import Mathlib.Data.Fintype.Sets

/-! Actual fair block-type experiment (9) and the conditional missing-bin
experiment (13). Witness position lists are specified by embeddings or
distinct finite sets, so repeated blocks across different bins do not
incorrectly turn their samples into independent permutations. -/

@[expose] public section
namespace DoubleCritical.FiniteExposure

open scoped BigOperators
open Finset DoubleCritical.FiniteAvoidance

noncomputable section
local instance witnessExposurePropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- Uniform independent fair bits attached to all blocks. -/
abbrev TypeSample (B : Type*) := B→Bool

def witnessRestriction {B : Type*} {q : ℕ} (f : Fin q ↪ B) (w : TypeSample B) :
    BitWord q := fun i => w (f i)

def badWitnessTypes {B : Type*} [Fintype B] {q : ℕ} (f : Fin q ↪ B) :
    Finset (TypeSample B) :=
  Finset.univ.filter (fun w => WitnessTypeBad (witnessRestriction f w))

def unusedBlocks {B : Type*} [Fintype B] {q : ℕ} (f : Fin q ↪ B) : Finset B :=
  ((Finset.univ : Finset (Fin q)).map f)ᶜ

/-- Any restriction and any independent assignments of all remaining blocks
give a whole outcome. -/
def assembleTypeSample {B : Type*} [Fintype B] {q : ℕ} (f : Fin q ↪ B)
    (w : BitWord q) (z : unusedBlocks f→Bool) : TypeSample B :=
  fun b => if h : ∃ i,f i=b then w (Classical.choose h)
    else z ⟨b,by
      refine Finset.mem_compl.mpr ?_
      intro hb
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hb
      exact h ⟨i,hi⟩⟩

theorem assemble_recover {B : Type*} [Fintype B] {q : ℕ} (f : Fin q ↪ B)
    (w : TypeSample B) :
    assembleTypeSample f (witnessRestriction f w) (fun b => w b.val)=w := by
  funext b
  unfold assembleTypeSample
  split
  · rename_i h
    exact congrArg w (Classical.choose_spec h)
  · rfl

/-- Cardinality of a product is independent of the actual finite-type
enumeration used for the product itself. -/
theorem card_prod_explicit_instances {X Y : Type*}
    (xF : Fintype X) (yF : Fintype Y) (pF : Fintype (X × Y)) :
    @Fintype.card (X × Y) pF = @Fintype.card X xF * @Fintype.card Y yF :=
  Eq.trans
    (@Fintype.card_congr (X × Y) (X × Y) pF
      (@instFintypeProd X Y xF yF) (Equiv.refl (X × Y)))
    (@Fintype.card_prod X Y xF yF)

/-- Count the exception-code product abstractly over the unused coordinate
type, independently of its ambient construction and finite enumeration. -/
theorem exceptionalCode_card {U : Type*} (q : ℕ) (uF : Fintype U)
    (codeF : Fintype ((Bool × Option (Fin q)) × (U → Bool))) :
    @Fintype.card ((Bool × Option (Fin q)) × (U → Bool)) codeF =
      2*(q+1)*2^(@Fintype.card U uF) := by
  let oF : Fintype (Option (Fin q)) := inferInstance
  let aF : Fintype (Bool × Option (Fin q)) :=
    @instFintypeProd Bool (Option (Fin q)) Bool.fintype oF
  let cF : Fintype (U → Bool) :=
    @Pi.instFintype U (fun _ => Bool) (Classical.decEq U) uF (fun _ => Bool.fintype)
  have hO : @Fintype.card (Option (Fin q)) oF = q + 1 := by
    calc
      _ = @Fintype.card (Fin q) (Fin.fintype q) + 1 :=
        Eq.trans (@Fintype.card_congr _ _ oF _ (Equiv.refl (Option (Fin q))))
          (@Fintype.card_option (Fin q) (Fin.fintype q))
      _ = _ := congrArg (fun n : ℕ => n + 1) (Fintype.card_fin q)
  have hA : @Fintype.card (Bool × Option (Fin q)) aF = 2*(q+1) := by
    calc
      _ = @Fintype.card Bool Bool.fintype * @Fintype.card (Option (Fin q)) oF :=
        @Fintype.card_prod Bool (Option (Fin q)) Bool.fintype oF
      _ = _ := by rw [Fintype.card_bool,hO]
  have hC : @Fintype.card (U → Bool) cF = 2^(@Fintype.card U uF) := by
    calc
      _ = @Fintype.card Bool Bool.fintype ^ @Fintype.card U uF :=
        @Fintype.card_fun U Bool (Classical.decEq U) uF Bool.fintype
      _ = _ := by rw [Fintype.card_bool]
  exact (card_prod_explicit_instances aF cF codeF).trans
    (by rw [hA,hC])

theorem badWitness_type_count {B : Type*} [Fintype B] {q : ℕ}
    (f : Fin q ↪ B) :
    (badWitnessTypes f).card ≤ 2*(q+1)*2^(Fintype.card B-q) := by
  classical
  let code := (Finset.univ : Finset ((Bool×Option (Fin q)) × (unusedBlocks f→Bool)))
  let decode : ((Bool×Option (Fin q)) × (unusedBlocks f→Bool))→TypeSample B :=
    fun a => assembleTypeSample f (exceptionalWord a.1) a.2
  have hs : badWitnessTypes f ⊆ code.image decode := by
    intro w hw
    obtain ⟨a,ha⟩ := witnessBad_has_exception_code (Finset.mem_filter.mp hw).2
    refine Finset.mem_image.mpr ⟨(a,fun b => w b.val),Finset.mem_univ _,?_⟩
    exact (by simpa only [decode,ha] using assemble_recover f w)
  calc
    _ ≤ (code.image decode).card := Finset.card_le_card hs
    _ ≤ code.card := Finset.card_image_le
    _ = _ := by
      rw [show code.card = Fintype.card ((Bool × Option (Fin q)) × (unusedBlocks f → Bool)) from Finset.card_univ]
      let U := unusedBlocks f
      let uF : Fintype U := Finset.fintypeCoeSort U
      have hU : @Fintype.card U uF = Fintype.card B - q := by
        calc
          _ = U.card := @Fintype.card_coe B U uF
          _ = _ := by
            have hcard : (unusedBlocks f).card = Fintype.card B - q := by
              rw [unusedBlocks,Finset.card_compl,Finset.card_map,Finset.card_univ,Fintype.card_fin]
            exact hcard
      exact (exceptionalCode_card q uF
        (inferInstance : Fintype ((Bool × Option (Fin q)) × (unusedBlocks f → Bool)))).trans
        (congrArg (fun n : ℕ => 2*(q+1)*2^n) hU)

/-- Exactly the ratio 2(q+1)/2^q, for distinct witnessed blocks of the
actual independent type assignment. -/
theorem badWitness_type_ratio {B : Type*} [Fintype B] {q : ℕ}
    (f : Fin q ↪ B) :
    (badWitnessTypes f).card*2^q ≤ Fintype.card (TypeSample B)* (2*(q+1)) := by
  have hq : q≤Fintype.card B := by
    simpa using Fintype.card_le_of_injective f f.injective
  calc
    _ ≤ (2*(q+1)*2^(Fintype.card B-q))*2^q :=
      Nat.mul_le_mul_right _ (badWitness_type_count f)
    _ = (2*(q+1))*2^Fintype.card B := by
      rw [Nat.mul_assoc,←pow_add,Nat.sub_add_cancel hq]
    _ = _ := by simp [TypeSample,Fintype.card_pi,Nat.mul_comm]

/-- The union bound (9) for an actual finite bin list, including repeated
lists, across all type assignments. -/
theorem witness_type_union {B I : Type*} [Fintype B] [Fintype I] {q : ℕ}
    (f : I→(Fin q ↪ B)) :
    ((Finset.univ : Finset I).biUnion (fun i => badWitnessTypes (f i))).card*2^q ≤
      Fintype.card I * Fintype.card (TypeSample B) * (2*(q+1)) := by
  simpa using union_ratio (Finset.univ : Finset I) (fun i => badWitnessTypes (f i))
    (2^q) (2*(q+1)) (fun i _ => badWitness_type_ratio (f i))

/-- Exact conditional probability ≤ d^-j when the fixed foreign union
has at most one d-th of the ordinary positions in the unexposed block. -/
theorem perm_landing_reciprocal {A : Type*} [Fintype A] {j : ℕ}
    (f : Fin j ↪ A) (U : Finset A) (d : ℕ)
    (hd : d*U.card≤Fintype.card A) :
    (permLanding f U).card*d^j ≤ Fintype.card (Equiv.Perm A) := by
  by_cases hu : U.card=0
  · cases j with
    | zero => simpa using (permLanding f U).card_le_univ
    | succ j =>
      rw [perm_landing_count,hu,Nat.zero_descFactorial_succ]
      simp
  · have hp := perm_landing_ratio f U
    have hpow := Nat.pow_le_pow_left hd j
    rw [mul_pow] at hpow
    have hc : (permLanding f U).card*d^j*U.card^j ≤
        Fintype.card (Equiv.Perm A)*U.card^j := by
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ hpow).trans hp
    exact Nat.le_of_mul_le_mul_right hc (Nat.pow_pos (Nat.pos_of_ne_zero hu))

/-- Enumerate the finite set of selected positions by a real embedding. -/
def embedPositions {A : Type*} (T : Finset A) : Fin T.card ↪ A :=
  (Fintype.equivFinOfCardEq (by simp : Fintype.card T=T.card)).symm.toEmbedding.trans
    (Function.Embedding.subtype (·∈T))

/-- Actual set of designated positions per unexposed block. Every position
in a block appears at most once even if several missing bins use it. E/F
must supply distinct witness names within a shared block. -/
def witnessSelections {B : Type*} [Fintype B] {A : B→Type*}
    [∀ b,Fintype (A b)] (T : ∀ b,Finset (A b)) (J : ℕ) :
    Finset (∀ b,Finset (A b)) :=
  (Fintype.piFinset (fun b => (T b).powerset)).filter (fun S => J≤∑ b,(S b).card)

def selectedLanding {B : Type*} [Fintype B] {A : B→Type*}
    [∀ b,Fintype (A b)] (S U : ∀ b,Finset (A b)) :
    Finset (∀ b,Equiv.Perm (A b)) :=
  rectangle (fun b => permLanding (embedPositions (S b)) (U b))

/-- Every actual selected position is occupied by a vertex in the fixed
foreign union, with distinct positions in each block sampled without
replacement, and distinct unexposed blocks sampled independently. -/
theorem mem_selectedLanding {B : Type*} [Fintype B] {A : B→Type*}
    [∀ b,Fintype (A b)] (S U : ∀ b,Finset (A b)) (σ : ∀ b,Equiv.Perm (A b)) :
    σ∈selectedLanding S U ↔ ∀ b,∀ x∈S b,σ b x∈U b := by
  classical
  simp only [selectedLanding,rectangle,Fintype.mem_piFinset,permLanding,
    Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h b x hx
    let y : S b := ⟨x,hx⟩
    let e : S b ≃ Fin (S b).card := Fintype.equivFinOfCardEq (by simp)
    have he : embedPositions (S b) (e y)=x := by
      change (e.symm (e y)).val = x
      simp [y]
    exact he ▸ h b (e y)
  · intro h b i
    exact h b _ ((Fintype.equivFinOfCardEq (by simp :
      Fintype.card (S b)=(S b).card)).symm i).property

theorem selected_landing_ratio {B : Type*} [Fintype B] {A : B→Type*}
    [∀ b,Fintype (A b)] (S U : ∀ b,Finset (A b)) (d : ℕ)
    (h : ∀ b,d*(U b).card≤Fintype.card (A b)) :
    (selectedLanding S U).card*d^(∑ b,(S b).card) ≤
      Fintype.card (∀ b,Equiv.Perm (A b)) := by
  have hb b := perm_landing_reciprocal (embedPositions (S b)) (U b) d (h b)
  have ht := rectangle_ratio (fun b => permLanding (embedPositions (S b)) (U b))
    (fun b => d^(S b).card) (fun _ => 1) (fun b => by simpa using hb b)
  simpa [selectedLanding,Finset.prod_pow_eq_pow_sum] using ht

/-- Allow EVERY subset of designated positions of sufficient size,
including any positions that later receive marks or deleted vertices.
With ∑ |T b| = q*u and J=(q−200−h)*u, d=12, this is exactly the
conditional numerator of (13) for the fixed missing/foreign lists. -/
theorem missing_bin_conditioned {B : Type*} [Fintype B] {A : B→Type*}
    [∀ b,Fintype (A b)] (T U : ∀ b,Finset (A b)) (d J : ℕ)
    (hd : 0<d) (h : ∀ b,d*(U b).card≤Fintype.card (A b)) :
    ((witnessSelections T J).biUnion (fun S => selectedLanding S U)).card*d^J ≤
      2^(∑ b,(T b).card)*Fintype.card (∀ b,Equiv.Perm (A b)) := by
  have hb : ∀ S∈witnessSelections T J,
      (selectedLanding S U).card*d^J ≤ Fintype.card (∀ b,Equiv.Perm (A b))*1 := by
    intro S hS
    have hJ := (Finset.mem_filter.mp hS).2
    simpa using (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd hJ)).trans
      (selected_landing_ratio S U d h)
  have hun := union_ratio (witnessSelections T J) (fun S => selectedLanding S U)
    (d^J) 1 hb
  have hsel : (witnessSelections T J).card≤2^(∑ b,(T b).card) := by
    unfold witnessSelections
    have hle := Finset.card_filter_le (Fintype.piFinset (fun b => (T b).powerset))
      (fun S => J≤∑ b,(S b).card)
    simpa only [Fintype.card_piFinset,Finset.card_powerset,Finset.prod_pow_eq_pow_sum] using hle
  have hun' : ((witnessSelections T J).biUnion (fun S => selectedLanding S U)).card*d^J ≤
      (witnessSelections T J).card*Fintype.card (∀ b,Equiv.Perm (A b)) := by
    simpa only [Nat.mul_one] using hun
  exact hun'.trans (Nat.mul_le_mul_right (Fintype.card (∀ b,Equiv.Perm (A b))) hsel)

end

end DoubleCritical.FiniteExposure
