module

public import DoubleCritical.PrivateCover.BoxInterface
public import DoubleCritical.SuccessorWinners
import Lean.Elab.Tactic.Omega

/-! §4, finite products. This module uses only the exact abstract
Lemma 3.1 reporting/cover interface, not any graph or coloring assumption.
Valid products are indexed by the reporting group, its indicated point,
and every other allowed factor box. The same ordered cover is used for
all products of a fixed label and index. -/
@[expose] public section
namespace DoubleCritical.ProductIsolation

open DoubleCritical.PrivateCover

def pointBox {n : ℕ} (w : Word n) : Box n := fun i => some (w i)
def freeBox (n : ℕ) : Box n := fun _ => none

theorem matches_point_iff {n : ℕ} (a b : Word n) :
    Matches (pointBox a) b ↔ b=a := by
  constructor
  · intro h
    funext i
    exact h i (a i) rfl
  · rintro rfl
    intro i v hv
    exact Option.some.inj hv

theorem matches_free {n : ℕ} (w : Word n) : Matches (freeBox n) w := by
  intro i a h
  cases h

theorem permitted_point_eq {n : ℕ} (w : Word n) (i : Fin n) (v : Bool)
    (h : Permits (pointBox w) i v) : w i=v := by
  rcases h with h | h
  · cases h
  · exact Option.some.inj h

theorem exists_permitted {n : ℕ} (B : Box n) (i : Fin n) :
    ∃ v, Permits B i v := by
  cases h : B i with
  | none => exact ⟨false,Or.inl h⟩
  | some v => exact ⟨v,Or.inr h⟩

/-- Independent choices can obey any one prescribed permitted bit of
the product. This lemma applies to arbitrary word predicates, rather
than assuming each group is freely chosen. -/
theorem choose_product_with_bit {b : ℕ} {width : Fin b → ℕ}
    (positive : ∀ g, 0<width g) (B : ∀ g, Box (width g))
    (Good : ∀ g, Word (width g) → Prop)
    (h : ∀ g k v, Permits (B g) k v → ∃ w, Good g w ∧ w k=v)
    (g₀ : Fin b) (i₀ : Fin (width g₀)) (v₀ : Bool)
    (allowed : Permits (B g₀) i₀ v₀) :
    ∃ w : (g : Fin b) → Word (width g),
      (∀ g, Good g (w g)) ∧ w g₀ i₀=v₀ := by
  classical
  have base : ∀ g, ∃ w, Good g w := by
    intro g
    let i : Fin (width g) := ⟨0,positive g⟩
    obtain ⟨v,hv⟩ := exists_permitted (B g) i
    obtain ⟨w,hw,_⟩ := h g i v hv
    exact ⟨w,hw⟩
  let u : (g : Fin b) → Word (width g) := fun g => Classical.choose (base g)
  have hu : ∀ g, Good g (u g) := fun g => Classical.choose_spec (base g)
  obtain ⟨s,hs,hbit⟩ := h g₀ i₀ v₀ allowed
  let w : (g : Fin b) → Word (width g) :=
    fun g => if e : g=g₀ then e.symm ▸ s else u g
  refine ⟨w,?_,?_⟩
  · intro g
    by_cases e : g=g₀
    · subst g
      simpa [w] using hs
    · simpa [w,e] using hu g
  · simpa [w] using hbit

/-- Each group reports one member of its prescribed block and a cyclic
index. The choice of ordered-pair cover depends only on group, label,
and index. These hypotheses are precisely the local instances supplied
by Lemma 3.1 for enlarged block alphabets. -/
structure ReportSystem (L : Type*) (b ell : ℕ) (width : Fin b → ℕ) where
  blocks : Fin b → Finset L
  positive : ∀ g, 0 < width g
  report : ∀ g, Word (width g) → L × Fin ell
  sound : ∀ g w, (report g w).1 ∈ blocks g
  fixedBit : ∀ g l, l ∈ blocks g → ∀ i k v,
    ∃ w, report g w=(l,i) ∧ w k=v
  cover : ∀ g, L → Fin ell → Finset (Box (width g))
  cover_exact : ∀ g l, l ∈ blocks g → ∀ i w,
    report g w ≠ (l,cyclicSucc i) ↔ ∃ c∈cover g l i, Matches c w
  private_point : ∀ g l, l ∈ blocks g → ∀ i c, c ∈ cover g l i →
    ∀ k v, Permits c k v →
    ∃ w, report g w=(l,cyclicPred i) ∧ w k=v ∧ PrivateIn (cover g l i) c w

/-- Adapt the exact Lemma 3.1 interface on the actual enlarged block
subtype. No alphabet extension or surjectivity on absent labels. -/
noncomputable def reportSystemOfPrivateCover {L : Type*} {b ell : ℕ}
    {width : Fin b → ℕ} (B : Fin b → Finset L) (hpos : ∀ g, 0<width g)
    (he : 3≤ell)
    (ρ : ∀ g, Word (width g) → {l : L // l∈B g} × Fin ell)
    (hρ : ∀ g, ReportingProperties (ρ g)) : ReportSystem L b ell width := by
  classical
  let r : ∀ g, Word (width g) → L × Fin ell :=
    fun g w => ((ρ g w).1.val,(ρ g w).2)
  have hcov (g : Fin b) (l : L) (h : l∈B g) (i : Fin ell) :
      ∃ C : Finset (Box (width g)),
      (∀ w, ρ g w ≠ ((⟨l,h⟩ : {x : L // x∈B g}),cyclicSucc i) ↔
        ∃ c∈C, Matches c w) ∧
      (∀ c∈C, ∀ k v, Permits c k v →
        ∃ w, ρ g w=((⟨l,h⟩ : {x : L // x∈B g}),cyclicPred i) ∧
          w k=v ∧ PrivateIn C c w) := by
    apply (hρ g).2
    intro e
    exact cyclicPred_ne_succ he i (congrArg Prod.snd e).symm
  let C : ∀ g, L → Fin ell → Finset (Box (width g)) :=
    fun g l i => if h : l∈B g then Classical.choose (hcov g l h i) else ∅
  have lift_eq (g : Fin b) (w : Word (width g)) (l : L) (h : l∈B g) (i : Fin ell) :
      r g w=(l,i) ↔ ρ g w=((⟨l,h⟩ : {x : L // x∈B g}),i) := by
    constructor
    · intro e
      apply Prod.ext
      · apply Subtype.ext
        exact congrArg Prod.fst e
      · exact congrArg (fun x : L × Fin ell => x.2) e
    · intro e
      exact Prod.ext (congrArg (fun x : {x : L // x∈B g} × Fin ell => x.1.val) e)
        (congrArg (fun x : {x : L // x∈B g} × Fin ell => x.2) e)
  refine ⟨B,hpos,r,?_,?_,C,?_,?_⟩
  · intro g w
    exact (ρ g w).1.property
  · intro g l h i k v
    obtain ⟨w,hw,hbit⟩ := (hρ g).1 (⟨l,h⟩,i) k v
    exact ⟨w,(lift_eq g w l h i).2 hw,hbit⟩
  · intro g l h i w
    have hspec := (Classical.choose_spec (hcov g l h i)).1 w
    rw [show C g l i = Classical.choose (hcov g l h i) by simp [C,h]]
    constructor
    · intro hr
      apply hspec.1
      exact fun e => hr ((lift_eq g w l h _).2 e)
    · intro hc e
      exact (hspec.2 hc) ((lift_eq g w l h _).1 e)
  · intro g l h i c hc k v hv
    have hC : C g l i = Classical.choose (hcov g l h i) := by simp [C,h]
    rw [hC] at hc
    obtain ⟨w,hw,hbit,hpriv⟩ :=
      (Classical.choose_spec (hcov g l h i)).2 c hc k v hv
    exact ⟨w,(lift_eq g w l h _).2 hw,hbit,by simpa only [hC] using hpriv⟩

structure Product (b : ℕ) (width : Fin b → ℕ) where
  group : Fin b
  point : Word (width group)
  factors : ∀ g, Box (width g)

def label {L : Type*} {b ell : ℕ} {width : Fin b → ℕ}
    (S : ReportSystem L b ell width) (p : Product b width) : L :=
  (S.report p.group p.point).1

def index {L : Type*} {b ell : ℕ} {width : Fin b → ℕ}
    (S : ReportSystem L b ell width) (p : Product b width) : Fin ell :=
  (S.report p.group p.point).2

def Valid {L : Type*} {b ell : ℕ} {width : Fin b → ℕ}
    (S : ReportSystem L b ell width) (p : Product b width) : Prop :=
  p.factors p.group=pointBox p.point ∧
  (∀ h, h≠p.group → label S p ∈ S.blocks h →
    p.factors h ∈ S.cover h (label S p) (index S p)) ∧
  (∀ h, h≠p.group → label S p ∉ S.blocks h → p.factors h=freeBox (width h))

def Active {b : ℕ} {width : Fin b → ℕ}
    (p : Product b width) (w : ∀ g, Word (width g)) : Prop :=
  ∀ g, Matches (p.factors g) (w g)

theorem active_point {L : Type*} {b ell : ℕ} {width : Fin b → ℕ}
    {S : ReportSystem L b ell width} {p : Product b width}
    {w : ∀ g, Word (width g)} (hv : Valid S p) (ha : Active p w) :
    w p.group=p.point := by
  have h := ha p.group
  rw [hv.1] at h
  exact (matches_point_iff _ _).1 h

/-- An active product reports its own label. No group may report the
successor index of that label: the own group has the indicated point;
the remaining relevant groups are constrained by the exact cover. -/
theorem active_kept {L : Type*} {b ell : ℕ} {width : Fin b → ℕ}
    (S : ReportSystem L b ell width) (he : 3≤ell)
    {p : Product b width} {w : ∀ g, Word (width g)}
    (hv : Valid S p) (ha : Active p w) :
    Kept (fun g => S.report g (w g)) p.group := by
  have hp := active_point hv ha
  intro hx
  obtain ⟨g,hg⟩ := hx
  change S.report g (w g) =
    ((S.report p.group (w p.group)).1, cyclicSucc (S.report p.group (w p.group)).2) at hg
  rw [hp] at hg
  change S.report g (w g)=(label S p,cyclicSucc (index S p)) at hg
  by_cases eq : g=p.group
  · subst g
    rw [hp] at hg
    have e := congrArg Prod.snd hg
    exact cyclicSucc_ne_self (by omega) (index S p) e.symm
  · have hm : label S p ∈ S.blocks g := by
      have hsound := S.sound g (w g)
      rw [hg] at hsound
      exact hsound
    exact ((S.cover_exact g (label S p) hm (index S p) (w g)).2
      ⟨p.factors g,hv.2.1 g eq hm,ha g⟩) hg

/-- Conversely every kept report has at least one active product, by
choosing one actual box from each relevant cover and the full cube in
the other groups. -/
theorem exists_active_product {L : Type*} {b ell : ℕ} {width : Fin b → ℕ}
    (S : ReportSystem L b ell width) (w : ∀ g, Word (width g)) (g : Fin b)
    (hk : Kept (fun h => S.report h (w h)) g) :
    ∃ p : Product b width, Valid S p ∧ Active p w ∧
      p.group=g ∧ label S p=(S.report g (w g)).1 := by
  classical
  let l := (S.report g (w g)).1
  let i := (S.report g (w g)).2
  have each : ∀ h : Fin b, ∃ c : Box (width h),
      Matches c (w h) ∧ (h=g → c=pointBox (w h)) ∧
      (h≠g → l∈S.blocks h → c∈S.cover h l i) ∧
      (h≠g → l∉S.blocks h → c=freeBox (width h)) := by
    intro h
    by_cases e : h=g
    · exact ⟨pointBox (w h),(matches_point_iff _ _).2 rfl,fun _ => rfl,
        fun hn => (hn e).elim,fun hn => (hn e).elim⟩
    · by_cases hm : l∈S.blocks h
      · have hneq : S.report h (w h)≠(l,cyclicSucc i) :=
          fun hr => hk ⟨h,hr⟩
        obtain ⟨c,hc,hmatch⟩ := (S.cover_exact h l hm i (w h)).1 hneq
        exact ⟨c,hmatch,fun hn => (e hn).elim,fun _ _ => hc,
          fun _ hn => (hn hm).elim⟩
      · exact ⟨freeBox (width h),matches_free _,fun hn => (e hn).elim,
          fun _ hn => (hm hn).elim,fun _ _ => rfl⟩
  let c : ∀ h, Box (width h) := fun h => Classical.choose (each h)
  have hc := fun h => Classical.choose_spec (each h)
  let p : Product b width := ⟨g,w g,c⟩
  refine ⟨p,⟨(hc g).2.1 rfl,?_,?_⟩,fun h => (hc h).1,rfl,rfl⟩
  · intro h he hm
    exact (hc h).2.2.1 he hm
  · intro h he hm
    exact (hc h).2.2.2 he hm

/-- At every word active labels meet every original enlarged obstruction
block. This follows from successor retention and the exact local cover,
not from an assumption that a chosen target transversal is feasible. -/
theorem active_labels_transversal {L : Type*} {b ell : ℕ} {width : Fin b → ℕ}
    (S : ReportSystem L b ell width) (hbl : b<ell)
    (w : ∀ g, Word (width g)) :
    ∀ h : Fin b, ∃ p : Product b width, Valid S p ∧ Active p w ∧
      label S p∈S.blocks h := by
  intro h
  let l := (S.report h (w h)).1
  obtain ⟨g,hg,hk⟩ := exists_kept_label (fun k => S.report k (w k)) hbl l ⟨h,rfl⟩
  obtain ⟨p,hv,ha,_,hl⟩ := exists_active_product S w g hk
  exact ⟨p,hv,ha,by rw [hl,hg]; exact S.sound h (w h)⟩

end DoubleCritical.ProductIsolation
