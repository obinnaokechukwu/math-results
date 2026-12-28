module

public import DoubleCritical.PrivateCover.DoubledBits
public import DoubleCritical.PrivateCover.BinaryScalar
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic.Abel

/-!
# Exact lifted box partition and fixed-bit reachability

Lemma 3.1, last paragraph. Leave *all* directions in the flat's direction
space free, rather than only a selected basis. They span the space, so
this equivalent construction has exactly the required behavior and does
not add any bits. Fix all other directions, twice. The preimage of the
flat is partitioned by the resulting masks. Each box reaches every
point in that flat even after prescribing one bit allowed by its mask.
-/

@[expose] public section
namespace DoubleCritical.PrivateCover

open scoped BigOperators
variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V]
  [Module (ZMod 2) V]

abbrev TwinWord (I : Type*) := I→Bool→Bool
abbrev TwinBox (I : Type*) := I→Bool→Option Bool

def TwinMatches (b : TwinBox I) (w : TwinWord I) : Prop :=
  ∀ i k a,b i k=some a → w i k=a

def TwinPermits (b : TwinBox I) (i : I) (k a : Bool) : Prop :=
  b i k=none ∨ b i k=some a

def flatCoset (W : Submodule (ZMod 2) V) (p : V) : Set V :=
  {x | x-p∈W}

/-- Zero out the directions outside the flat, or inside it, respectively. -/
noncomputable def freeDirections (d : I→V) (W : Submodule (ZMod 2) V) :
    I→V := by classical exact fun i => if d i∈W then d i else 0

noncomputable def fixedDirections (d : I→V) (W : Submodule (ZMod 2) V) :
    I→V := by classical exact fun i => if d i∈W then 0 else d i

/-- Fix precisely the bits of directions outside W. -/
noncomputable def liftMask (d : I→V) (W : Submodule (ZMod 2) V)
    (base : TwinWord I) : TwinBox I := by
  classical
  exact fun i k => if d i∈W then none else some (base i k)

/-- Patch both bits of each free direction; fixed directions retain the
original base bits. -/
noncomputable def patchFree (d : I→V) (W : Submodule (ZMod 2) V)
    (base w : TwinWord I) : TwinWord I := by
  classical
  exact fun i k => if d i∈W then w i k else base i k

omit [Fintype I] [DecidableEq I] in
theorem liftMask_matches_iff (d : I→V) (W : Submodule (ZMod 2) V)
    (base w : TwinWord I) :
    TwinMatches (liftMask d W base) w ↔
      ∀ i, d i∉W → ∀ k,w i k=base i k := by
  classical
  constructor
  · intro h i hi k
    exact h i k (base i k) (by simp [liftMask,hi])
  · intro h i k a ha
    by_cases hi : d i∈W
    · simp [liftMask,hi] at ha
    · have he := Option.some.inj (by simpa [liftMask,hi] using ha)
      exact (h i hi k).trans he

omit [Fintype I] [DecidableEq I] in
theorem mask_patch_matches (d : I→V) (W : Submodule (ZMod 2) V)
    (base w : TwinWord I) :
    TwinMatches (liftMask d W base) (patchFree d W base w) := by
  classical
  apply (liftMask_matches_iff d W base _).mpr
  intro i hi k
  simp [patchFree,hi]

omit [Fintype I] [DecidableEq I] in
/-- Within one flat, distinct masks are disjoint: any shared word forces
both assignments to agree on every fixed coordinate. -/
theorem mask_unique (d : I→V) (W : Submodule (ZMod 2) V)
    (base₁ base₂ w : TwinWord I)
    (h₁ : TwinMatches (liftMask d W base₁) w)
    (h₂ : TwinMatches (liftMask d W base₂) w) :
    liftMask d W base₁=liftMask d W base₂ := by
  classical
  funext i k
  by_cases hi : d i∈W
  · simp [liftMask,hi]
  · simp only [liftMask,ite_eq_right hi]
    exact congrArg some (((liftMask_matches_iff d W _ _).mp h₁ i hi k).symm.trans
      ((liftMask_matches_iff d W _ _).mp h₂ i hi k))

omit [DecidableEq I] in
/-- Exact sum splitting for a patch, including both copies. -/
theorem patch_sum (d : I→V) (W : Submodule (ZMod 2) V)
    (base w : TwinWord I) :
    doubleBitSum d (patchFree d W base w)=
      doubleBitSum (fixedDirections d W) base+
      doubleBitSum (freeDirections d W) w := by
  classical
  unfold doubleBitSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : d i∈W
  · simp [patchFree,fixedDirections,freeDirections,hi]
  · simp [patchFree,fixedDirections,freeDirections,hi]

omit [DecidableEq I] in
theorem split_sum (d : I→V) (W : Submodule (ZMod 2) V) (w : TwinWord I) :
    doubleBitSum d w=doubleBitSum (fixedDirections d W) w+
      doubleBitSum (freeDirections d W) w := by
  have he : patchFree d W w w=w := by classical funext i k; simp [patchFree]
  simpa only [he] using patch_sum d W w w

omit [DecidableEq I] in
theorem fixed_sum_eq_of_matches (d : I→V) (W : Submodule (ZMod 2) V)
    (base w : TwinWord I) (h : TwinMatches (liftMask d W base) w) :
    doubleBitSum (fixedDirections d W) w=doubleBitSum (fixedDirections d W) base := by
  classical
  unfold doubleBitSum
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : d i∈W
  · simp [fixedDirections,hi]
  · have h0 := (liftMask_matches_iff d W base w).mp h i hi false
    have h1 := (liftMask_matches_iff d W base w).mp h i hi true
    simp [fixedDirections,hi,h0,h1]

omit [DecidableEq I] in
theorem free_sum_mem (d : I→V) (W : Submodule (ZMod 2) V)
    (w : TwinWord I) : doubleBitSum (freeDirections d W) w∈W := by
  classical
  unfold doubleBitSum
  apply W.sum_mem
  intro i _
  have hf : freeDirections d W i∈W := by
    by_cases hi : d i∈W <;> simp [freeDirections,hi,W.zero_mem]
  apply W.add_mem <;> split <;> simp [hf,W.zero_mem]

/-- The masks whose bases lie in the prescribed affine flat. This finite
family is a partition of its preimage. -/
def liftedMasks (d : I→V) (W : Submodule (ZMod 2) V) (p : V) :
    Set (TwinBox I) :=
  {b | ∃ base : TwinWord I,b=liftMask d W base ∧ doubleBitSum d base∈flatCoset W p}

omit [DecidableEq I] in
theorem liftMask_stays_in_flat (d : I→V) (W : Submodule (ZMod 2) V)
    (p : V) (base w : TwinWord I) (hb : doubleBitSum d base∈flatCoset W p)
    (hm : TwinMatches (liftMask d W base) w) :
    doubleBitSum d w∈flatCoset W p := by
  have hb' : doubleBitSum (fixedDirections d W) base-p∈W := by
    change doubleBitSum d base-p∈W at hb
    rw [split_sum d W base] at hb
    have hh := W.sub_mem hb (free_sum_mem d W base)
    convert hh using 1
    abel
  change doubleBitSum d w-p∈W
  rw [split_sum d W w,fixed_sum_eq_of_matches d W base w hm]
  have hh := W.add_mem hb' (free_sum_mem d W w)
  convert hh using 1
  abel

omit [DecidableEq I] in
theorem liftedMasks_partition (d : I→V) (W : Submodule (ZMod 2) V) (p : V)
    (w : TwinWord I) :
    doubleBitSum d w∈flatCoset W p ↔
      ∃! b : TwinBox I,b∈liftedMasks d W p ∧ TwinMatches b w := by
  classical
  constructor
  · intro hw
    refine ⟨liftMask d W w,⟨⟨w,rfl,hw⟩,?_⟩,?_⟩
    · exact (liftMask_matches_iff d W w w).mpr (fun _ _ _=>rfl)
    · rintro b ⟨⟨base,rfl,hbase⟩,hm⟩
      exact mask_unique d W base w w hm
        ((liftMask_matches_iff d W w w).mpr (fun _ _ _=>rfl))
  · rintro ⟨b,⟨⟨base,rfl,hbase⟩,hm⟩,_⟩
    exact liftMask_stays_in_flat d W p base w hbase hm

theorem binary_add_self (v : V) : v+v=0 := by
  calc
    v+v=(1:ZMod 2)•v+(1:ZMod 2)•v := by simp
    _=(1+1:ZMod 2)•v := (add_smul _ _ _).symm
    _=0 := by
      have htwo : (1+1:ZMod 2)=0 := by decide
      rw [htwo,zero_smul]

omit [DecidableEq I] in
/-- An actual span representation has a Boolean coefficient vector,
since ZMod 2 has precisely the scalars zero and one. -/
theorem span_bit_representation (d : I→V) (x : V)
    (hx : x∈Submodule.span (ZMod 2) (Set.range d)) :
    ∃ c : I→Bool,singleBitSum d c=x := by
  classical
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hx
  let c : I→Bool := fun i => decide (a i=1)
  refine ⟨c,?_⟩
  calc
    singleBitSum d c=∑ i,a i•d i := by
      unfold singleBitSum
      apply Finset.sum_congr rfl
      intro i _
      rcases binary_scalar_cases (a i) with h0|h1
      · have h01 : (0:ZMod 2)≠1 := by decide
        simp [c,h0,h01]
      · simp [c,h1]
    _=x := ha

/-- Every allowed bit in every lifted mask permits EVERY point of the
flat to be reached. No assumption of a private point or an output is
needed for this precise lifting lemma. -/
theorem liftMask_reaches_point (d : I→V) (W : Submodule (ZMod 2) V)
    (hspan : Submodule.span (ZMod 2) (Set.range (freeDirections d W))=W)
    (p : V) (b : TwinBox I) (hb : b∈liftedMasks d W p)
    (x : V) (hx : x∈flatCoset W p)
    (q : I) (k a : Bool) (hperm : TwinPermits b q k a) :
    ∃ w : TwinWord I,TwinMatches b w ∧ w q k=a ∧ doubleBitSum d w=x := by
  classical
  obtain ⟨base,rfl,hbase⟩ := hb
  let fixed := doubleBitSum (fixedDirections d W) base
  have hfixed : fixed-p∈W := by
    change doubleBitSum d base-p∈W at hbase
    rw [split_sum d W base] at hbase
    have hh := W.sub_mem hbase (free_sum_mem d W base)
    change doubleBitSum (fixedDirections d W) base-p∈W
    convert hh using 1
    abel
  have hdelta : x-fixed∈W := by
    change x-p∈W at hx
    have hh := W.sub_mem hx hfixed
    convert hh using 1
    abel
  have hs : x-fixed∈Submodule.span (ZMod 2) (Set.range (freeDirections d W)) :=
    hspan.symm ▸ hdelta
  have hcoeff := span_bit_representation (freeDirections d W) (x-fixed) hs
  obtain ⟨w,hw,hbit⟩ := doubleBit_reach (freeDirections d W)
    (fun i=>binary_add_self _) hcoeff q k a
  let z := patchFree d W base w
  refine ⟨z,mask_patch_matches d W base w,?_,?_⟩
  · by_cases hq : d q∈W
    · simp [z,patchFree,hq,hbit]
    · have hval : base q k=a := by
        change liftMask d W base q k=none ∨ liftMask d W base q k=some a at hperm
        simpa [liftMask,hq] using hperm
      simp [z,patchFree,hq,hval]
  · change doubleBitSum d (patchFree d W base w)=x
    rw [patch_sum,hw]
    change fixed+(x-fixed)=x
    abel

end DoubleCritical.PrivateCover
