module

public import DoubleCritical.PrivateCover.LiftedBoxes
public import DoubleCritical.PrivateCover.BoxInterface
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Option

/-!
# Actual family composition and index relabel for Lemma 3.1

An affine private cover on the point space is lifted to the union of
its precise preimage partitions. A chosen private point excludes every
mask of every different affine region; uniqueness of the mask in the
same preimage excludes all remaining masks. This yields all requested
private points even with one allowed bit prescribed. Finally a finite
bijection of the double-bit index to Fin n transfers the EXACT interface
ReportingProperties, including its finite box family.
-/

@[expose] public section
namespace DoubleCritical.PrivateCover

variable {I V U : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V]
  [Module (ZMod 2) V]

def TwinReportingProperties (ρ : TwinWord I→U) : Prop :=
  (∀ u i k a,∃ w,ρ w=u ∧ w i k=a) ∧
  (∀ a b : U,a≠b → ∃ C : Set (TwinBox I),
    (∀ w,ρ w≠a ↔ ∃ c∈C,TwinMatches c w) ∧
    (∀ c∈C,∀ i k v,TwinPermits c i k v →
      ∃ w,ρ w=b ∧ w i k=v ∧ TwinMatches c w ∧
        ∀ e∈C,e≠c → ¬TwinMatches e w))

/-- Exact intermediate geometry, to be supplied by actual affine covers
and the proven codimension/span lemma. One family for each ordered pair,
each of its regions has a coset representation with its actual direction
space spanned by the free directions of the fixed common list. -/
def GeometricReporting (d : I→V) (report : V→U) : Prop :=
  ∀ a b : U,a≠b → ∃ C : Set (Set V),
    (∀ F∈C,∃ (W : Submodule (ZMod 2) V) (p : V),
      F=flatCoset W p ∧
      Submodule.span (ZMod 2) (Set.range (freeDirections d W))=W) ∧
    (∀ x,report x≠a ↔ ∃ F∈C,x∈F) ∧
    (∀ F∈C,∃ x∈F,report x=b ∧ ∀ G∈C,G≠F → x∉G)

/-- The actual doubled map satisfies every twin-index reporting clause
once the independently proven point geometry is supplied. This proves
the family composition, not just an isolated bit lemma. -/
theorem twin_reporting_lift (d : I→V) (report : V→U)
    (hspan : Submodule.span (ZMod 2) (Set.range d)=⊤)
    (hsurj : Function.Surjective report)
    (hgeo : GeometricReporting d report) :
    TwinReportingProperties (fun w => report (doubleBitSum d w)) := by
  classical
  constructor
  · intro u i k a
    obtain ⟨x,hx⟩ := hsurj u
    have hxs : x∈Submodule.span (ZMod 2) (Set.range d) := by rw [hspan]; trivial
    obtain ⟨w,hw,hbit⟩ := doubleBit_reach d (fun _=>binary_add_self _)
      (span_bit_representation d x hxs) i k a
    exact ⟨w,by change report (doubleBitSum d w)=u; rw [hw];exact hx,hbit⟩
  · intro a b hab
    obtain ⟨C,hregions,hcov,hpriv⟩ := hgeo a b hab
    have hR (F : C) := hregions F.val F.property
    choose W p hW hs using hR
    let B : Set (TwinBox I) :=
      {c | ∃ F : C,c∈liftedMasks d (W F) (p F)}
    refine ⟨B,?_,?_⟩
    · intro w
      change report (doubleBitSum d w)≠a ↔ _
      constructor
      · intro hw
        obtain ⟨F,hF,hmem⟩ := (hcov _).mp hw
        let F' : C := ⟨F,hF⟩
        have hcoset : doubleBitSum d w∈flatCoset (W F') (p F') := (hW F') ▸ hmem
        obtain ⟨c,hc,_⟩ := (liftedMasks_partition d (W F') (p F') w).mp hcoset
        exact ⟨c,⟨F',hc.1⟩,hc.2⟩
      · rintro ⟨c,⟨F,hF⟩,hm⟩
        apply (hcov _).mpr
        obtain ⟨base,rfl,hbase⟩ := hF
        have hcoset := liftMask_stays_in_flat d (W F) (p F) base w hbase hm
        exact ⟨F.val,F.property,(hW F).symm ▸ hcoset⟩
    · rintro c ⟨F,hc⟩ i k v hv
      obtain ⟨x,hx,hb,hxpriv⟩ := hpriv F.val F.property
      have hcx : x∈flatCoset (W F) (p F) := hW F ▸ hx
      obtain ⟨w,hm,hbit,hsum⟩ := liftMask_reaches_point d (W F) (hs F)
        (p F) c hc x hcx i k v hv
      refine ⟨w,by change report (doubleBitSum d w)=b; rw [hsum];exact hb,hbit,hm,?_⟩
      rintro e ⟨G,he⟩ hne hem
      by_cases hGF : G=F
      · subst G
        obtain ⟨base₁,rfl,_⟩ := hc
        obtain ⟨base₂,rfl,_⟩ := he
        exact hne (mask_unique d (W F) base₂ base₁ w hem hm)
      · obtain ⟨base,rfl,hbase⟩ := he
        have hcoset := liftMask_stays_in_flat d (W G) (p G) base w hbase hem
        rw [hsum] at hcoset
        exact hxpriv G.val G.property (fun h => hGF (Subtype.ext h))
          ((hW G).symm ▸ hcoset)

variable {n : ℕ}

/-- Unflatten a Fin-indexed word into the literal twin indices. -/
def unflattenWord (e : Fin n≃I×Bool) (w : Word n) : TwinWord I :=
  fun i k=>w (e.symm (i,k))

def flattenWord (e : Fin n≃I×Bool) (w : TwinWord I) : Word n :=
  fun j=>w (e j).1 (e j).2

def flattenBox (e : Fin n≃I×Bool) (b : TwinBox I) : Box n :=
  fun j=>b (e j).1 (e j).2

omit [Fintype I] [DecidableEq I] in
theorem unflatten_flatten (e : Fin n≃I×Bool) (w : TwinWord I) :
    unflattenWord e (flattenWord e w)=w := by
  funext i k
  simp [unflattenWord,flattenWord]

omit [Fintype I] [DecidableEq I] in
theorem flattenBox_injective (e : Fin n≃I×Bool) :
    Function.Injective (flattenBox e) := by
  intro b c h
  funext i k
  have he := congrFun h (e.symm (i,k))
  simpa [flattenBox] using he

omit [Fintype I] [DecidableEq I] in
theorem matches_flatten (e : Fin n≃I×Bool) (b : TwinBox I) (w : Word n) :
    Matches (flattenBox e b) w ↔ TwinMatches b (unflattenWord e w) := by
  constructor
  · intro h i k a ha
    exact h (e.symm (i,k)) a (by simpa [flattenBox] using ha)
  · intro h j a ha
    have he := h (e j).1 (e j).2 a ha
    change w (e.symm ((e j).1,(e j).2))=a at he
    simpa using he

omit [Fintype I] [DecidableEq I] in
/-- Relabeling the twin indices preserves all exact quantifiers,
including the finite cover and each private point's prescribed bit. -/
theorem reporting_relabel (e : Fin n≃I×Bool) (ρ : TwinWord I→U)
    (hρ : TwinReportingProperties ρ) :
    ReportingProperties (fun w=>ρ (unflattenWord e w)) := by
  classical
  constructor
  · intro u j a
    obtain ⟨w,hw,hbit⟩ := hρ.1 u (e j).1 (e j).2 a
    refine ⟨flattenWord e w,?_,hbit⟩
    simpa only [unflatten_flatten] using hw
  · intro a b hab
    obtain ⟨C,hC,hpriv⟩ := hρ.2 a b hab
    let C' := (Set.toFinite (flattenBox e '' C)).toFinset
    have hmem (c : Box n) : c∈C' ↔ ∃ z∈C,flattenBox e z=c := by
      simp [C']
    refine ⟨C',?_,?_⟩
    · intro w
      constructor
      · intro h
        obtain ⟨z,hz,hm⟩ := (hC (unflattenWord e w)).mp h
        exact ⟨flattenBox e z,(hmem _).mpr ⟨z,hz,rfl⟩,(matches_flatten e z w).mpr hm⟩
      · rintro ⟨c,hc,hm⟩
        obtain ⟨z,hz,rfl⟩ := (hmem _).mp hc
        exact (hC _).mpr ⟨z,hz,(matches_flatten e z w).mp hm⟩
    · intro c hc j a hperm
      obtain ⟨z,hz,rfl⟩ := (hmem _).mp hc
      have hp : TwinPermits z (e j).1 (e j).2 a := hperm
      obtain ⟨w,hw,hbit,hm,hother⟩ := hpriv z hz (e j).1 (e j).2 a hp
      refine ⟨flattenWord e w,?_,hbit,?_⟩
      · simpa only [unflatten_flatten] using hw
      · refine ⟨(matches_flatten e z _).mpr (by simpa only [unflatten_flatten] using hm),?_⟩
        intro c' hc' hne hmc
        obtain ⟨z',hz',rfl⟩ := (hmem _).mp hc'
        have hneq : z'≠z := fun he=>hne (he ▸ rfl)
        exact hother z' hz' hneq (by
          simpa only [unflatten_flatten] using (matches_flatten e z' _).mp hmc)

end DoubleCritical.PrivateCover
