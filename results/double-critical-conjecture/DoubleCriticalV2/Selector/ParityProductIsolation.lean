module

public import DoubleCriticalV2.Selector.ParityProductCore

@[expose] public section
namespace DoubleCritical.V2.Parity

open DoubleCritical.Cube
open DoubleCritical.ProductIsolation

variable {I L : Type*} {ell w : ℕ} {B : I → Finset L}
variable (R : ∀ g, GroupReporter (B g) ell w)

/-- A local witness fixes its requested bit and reports a label in D.
The reporting group retains its actual point; each competing group
reports the predecessor and uses the private point of its actual box. -/
def GroupGood (o : ProductOccurrence R) (D : Set L) (t : I)
    (i : Fin w) (v : Bool) (x : Word w) : Prop :=
  x i=v ∧ ((R t).report x).1.val∈D ∧
  (t=o.g → x=o.point) ∧
  ∀ (hne : t≠o.g) (hmem : pointLabel R o.g o.point ∈ B t),
    (R t).report x =
      (⟨pointLabel R o.g o.point,hmem⟩,cyclePrev ((R o.g).report o.point).2) ∧
    Matches ((R t).box (forbiddenSymbol R o.g o.point ⟨t,hne,hmem⟩)
      (o.avoiding ⟨t,hne,hmem⟩)) x ∧
    ∀ a, Matches ((R t).box (forbiddenSymbol R o.g o.point ⟨t,hne,hmem⟩) a) x →
      a=o.avoiding ⟨t,hne,hmem⟩

theorem group_good_exists (hmod : ell%4=0) (hell : 3≤ell)
    (o : ProductOccurrence R) (D : Set L) (hD : Transversal B D)
    (ho : productLabel R o∈D) (t : I) (i : Fin w) (v : Bool)
    (hallow : ∀ b, productBox R o t i=some b → v=b) :
    ∃ x : Word w, GroupGood R o D t i v x := by
  classical
  by_cases ht : t=o.g
  · subst t
    have hv : v=o.point i := hallow _ (by simp [productBox])
    exact ⟨o.point,hv.symm,ho,fun _ => rfl,fun hn _ => (hn rfl).elim⟩
  · by_cases hl : pointLabel R o.g o.point∈B t
    · let T : Competitor R o.g o.point := ⟨t,ht,hl⟩
      let a := forbiddenSymbol R o.g o.point T
      let b : GroupSymbol (B t) ell :=
        (⟨pointLabel R o.g o.point,hl⟩,cyclePrev ((R o.g).report o.point).2)
      have hcol : GroupColor b = !GroupColor a :=
        cycle_opposite_neighbors hmod ((R o.g).report o.point).2
      have ha : AllowsPrescription ((R t).box a (o.avoiding T)) (some (i,v)) := by
        intro u hu
        exact hallow u (by simpa [productBox,ht,hl,a,T] using hu)
      obtain ⟨x,hx,hbit,hm,hpriv⟩ := (R t).privatePoint a b hcol (o.avoiding T) i v ha
      refine ⟨x,hbit,?_,fun he => (ht he).elim,?_⟩
      · rw [hx]
        exact ho
      · intro hn hp
        exact ⟨hx,hm,hpriv⟩
    · obtain ⟨a,ha,hmem⟩ := hD t
      let b : GroupSymbol (B t) ell := (⟨a,ha⟩,⟨0,by omega⟩)
      obtain ⟨x,hx,hi⟩ := (R t).prescribed b i v
      refine ⟨x,hi,?_,fun he => (ht he).elim,fun hn hp => (hl hp).elim⟩
      rw [hx]
      exact hmem

/-- Isolate a particular product occurrence while prescribing one
physical bit in any group. This proves actual occurrence equality,
including all the avoiding-box indices. -/
theorem product_isolated_word [Fintype I] (hbound : Fintype.card I<ell)
    (hell : 3≤ell) (hmod : ell%4=0) (hw : 0<w)
    (o : ProductOccurrence R) (D : Set L) (hD : Transversal B D)
    (ho : productLabel R o∈D) (q : I) (p : Fin w) (v : Bool)
    (ha : ∀ b, productBox R o q p=some b → v=b) :
    ∃ x : ProductWord I w, productMatches R o x ∧ x q p=v ∧
      productActiveLabels R x ⊆ D ∧
      ∀ o', productMatches R o' x → productLabel R o'=productLabel R o → o'=o := by
  classical
  let i (t : I) : Fin w := if t=q then p else ⟨0,hw⟩
  let bit (t : I) : Bool :=
    if t=q then v else (productBox R o t (i t)).getD false
  have hallow (t : I) : ∀ b, productBox R o t (i t)=some b → bit t=b := by
    intro b hb
    by_cases ht : t=q
    · subst t
      have hh : productBox R o q p=some b := by simpa [i] using hb
      simpa [bit] using ha b hh
    · simp [bit,ht,hb]
  have hg (t : I) : ∃ y : Word w, GroupGood R o D t (i t) (bit t) y :=
    group_good_exists R hmod hell o D hD ho t (i t) (bit t) (hallow t)
  choose x hx using hg
  have hg0 : x o.g=o.point := (hx o.g).2.2.1 rfl
  have hm : productMatches R o x := (productMatches_iff R o x).mpr
    ⟨hg0,fun t => ((hx t.val).2.2.2 t.property.1 t.property.2).2.1⟩
  have hi : x q p=v := by simpa [i,bit] using (hx q).1
  have hd : productActiveLabels R x ⊆ D := by
    intro a ha'
    obtain ⟨t,ht⟩ := (activeLabels_reported R hbound (by omega) x a).mp ha'
    exact ht ▸ (hx t).2.1
  have hother (t : I) (ht : t≠o.g)
      (hlabel : (reportPair R x t).1=(reportPair R x o.g).1) :
      (reportPair R x t).2=cyclePrev (reportPair R x o.g).2 := by
    have hmem := ((R t).report (x t)).1.property
    unfold reportPair at hlabel ⊢
    rw [hg0] at hlabel ⊢
    have hb : pointLabel R o.g o.point∈B t := by
      change ((R t).report (x t)).1.val = ((R o.g).report o.point).1.val at hlabel
      unfold pointLabel
      rw [← hlabel]
      exact hmem
    have h := ((hx t).2.2.2 ht hb).1
    exact congrArg Prod.snd h
  have hu := (kept_unique_of_predecessors (reportPair R x) hell o.g hother).2
  refine ⟨x,hm,hi,hd,?_⟩
  intro o' hm' hlabel
  have hp' := ((productMatches_iff R o' x).mp hm').1
  have hk' := product_active_kept R (by omega) o' x hm'
  have hlabel' : (reportPair R x o'.g).1=(reportPair R x o.g).1 := by
    unfold reportPair
    rw [hp',hg0]
    exact hlabel
  have hgroup : o'.g=o.g := hu o'.g hlabel' hk'
  have hpoint : o'.point=o.point := hp'.symm.trans ((congrArg x hgroup).trans hg0)
  rcases o with ⟨g,r,f⟩
  rcases o' with ⟨g',r',f'⟩
  change g'=g at hgroup
  change r'=r at hpoint
  subst g'
  subst r'
  have hf : f'=f := by
    funext t
    have hm'' := ((productMatches_iff R ⟨g,r,f'⟩ x).mp hm').2 t
    exact ((hx t.val).2.2.2 t.property.1 t.property.2).2.2 (f' t) hm''
  subst f'
  rfl

end DoubleCritical.V2.Parity
