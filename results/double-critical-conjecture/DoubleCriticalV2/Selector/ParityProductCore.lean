module

public import DoubleCriticalV2.Selector.CycleSuppression

@[expose] public section
namespace DoubleCritical.V2.Parity

open DoubleCritical.Cube
open DoubleCritical.ProductIsolation

abbrev GroupSymbol {L : Type*} (B : Finset L) (ell : ℕ) := B × Fin ell

def GroupColor {L : Type*} {B : Finset L} {ell : ℕ} (a : GroupSymbol B ell) : Bool :=
  cycleColor a.2

structure GroupReporter {L : Type*} (B : Finset L) (ell w : ℕ) where
  report : Word w → GroupSymbol B ell
  A : GroupSymbol B ell → Type
  box : ∀ a, A a → Cell w
  finiteA : ∀ a, Finite (A a)
  prescribed : ∀ a i b, ∃ x, report x=a ∧ x i=b
  avoidance : ∀ a x, report x≠a ↔ ∃ o : A a, Matches (box a o) x
  privatePoint : ∀ a b, GroupColor b = !GroupColor a →
    ∀ (o : A a) (i : Fin w) (v : Bool), AllowsPrescription (box a o) (some (i,v)) →
    ∃ x, report x=b ∧ x i=v ∧ Matches (box a o) x ∧
      ∀ o', Matches (box a o') x → o'=o

/-- One reporter for every obstruction block, using the precise new
parity-cover theorem, rather than the stronger v1 reporting hypothesis. -/
theorem group_reporter_exists {L : Type*} (B : Finset L) (ell j : ℕ)
    (hB : B.Nonempty) (hell : 4≤ell) (hsize : B.card*ell≤2^j) :
    Nonempty (GroupReporter B ell (6*j+2)) := by
  classical
  obtain ⟨l,hl⟩ := hB
  have hn : ∀ c : Bool, Nonempty {a : GroupSymbol B ell // GroupColor a=c} := by
    intro c
    cases c
    · exact ⟨⟨(⟨l,hl⟩,⟨0,by omega⟩),rfl⟩⟩
    · exact ⟨⟨(⟨l,hl⟩,⟨2,by omega⟩),rfl⟩⟩
  have hc : ∀ c : Bool, Fintype.card {a : GroupSymbol B ell // GroupColor a=c}≤2^j := by
    intro c
    calc
      _ ≤ Fintype.card (GroupSymbol B ell) := Fintype.card_subtype_le _
      _ = B.card*ell := by rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
      _ ≤ 2^j := hsize
  obtain ⟨report,A,boxes,hfinite,hpres,havoid,hpriv⟩ :=
    parity_reporting_exists j (GroupColor (B:=B) (ell:=ell)) hn hc
  exact ⟨⟨report,A,boxes,hfinite,hpres,havoid,hpriv⟩⟩

theorem group_reporters_of_budget {I L : Type*} (B : I → Finset L) (b s0 j : ℕ)
    (hB : ∀ g, (B g).Nonempty) (hsize : ∀ g, (B g).card≤s0)
    (hcap : s0*(b+4)≤2^j) :
    Nonempty (∀ g, GroupReporter (B g) (cycleLength b) (6*j+2)) := by
  classical
  have h (g : I) : Nonempty (GroupReporter (B g) (cycleLength b) (6*j+2)) :=
    group_reporter_exists (B g) (cycleLength b) j (hB g) (cycleLength_bounds b).2.2.1
      ((Nat.mul_le_mul (hsize g) (cycleLength_bounds b).2.1).trans hcap)
  exact ⟨fun g => Classical.choice (h g)⟩

variable {I L : Type*} {ell w : ℕ} {B : I → Finset L}
variable (R : ∀ g, GroupReporter (B g) ell w)

abbrev ProductWord (I : Type*) (w : ℕ) := I → Word w

def reportPair (x : ProductWord I w) (g : I) : L × Fin ell :=
  (((R g).report (x g)).1.val,((R g).report (x g)).2)

def pointLabel (g : I) (p : Word w) : L := ((R g).report p).1.val

abbrev Competitor (g : I) (p : Word w) := {t : I // t≠g ∧ pointLabel R g p ∈ B t}

def forbiddenSymbol (g : I) (p : Word w) (t : Competitor R g p) :
    GroupSymbol (B t.val) ell :=
  (⟨pointLabel R g p,t.property.2⟩,cycleSucc ((R g).report p).2)

/-- Each product occurs at one reporting point, with precisely one
avoiding-box occurrence in each competing group and no irrelevant data
in noncompetitors. Equal labels are not identified. -/
structure ProductOccurrence where
  g : I
  point : Word w
  avoiding : (t : Competitor R g point) → (R t.val).A (forbiddenSymbol R g point t)

def productLabel (o : ProductOccurrence R) : L := pointLabel R o.g o.point

noncomputable def productBox (o : ProductOccurrence R) : I → Cell w := by
  classical
  exact fun t i =>
    if h : t=o.g then some (o.point i)
    else if h' : pointLabel R o.g o.point ∈ B t then
      (R t).box (forbiddenSymbol R o.g o.point ⟨t,h,h'⟩)
        (o.avoiding ⟨t,h,h'⟩) i
    else none

def productMatches (o : ProductOccurrence R) (x : ProductWord I w) : Prop :=
  ∀ t, Matches (productBox R o t) (x t)

theorem productMatches_iff (o : ProductOccurrence R) (x : ProductWord I w) :
    productMatches R o x ↔ x o.g=o.point ∧
      ∀ t : Competitor R o.g o.point,
        Matches ((R t.val).box (forbiddenSymbol R o.g o.point t) (o.avoiding t)) (x t.val) := by
  classical
  constructor
  · intro h
    constructor
    · apply (matches_point_iff o.point (x o.g)).mp
      intro i b hb
      exact h o.g i b (by simpa [productBox,point] using hb)
    · intro t i b hb
      exact h t.val i b (by simpa [productBox,t.property.1,t.property.2] using hb)
  · rintro ⟨hg,ht⟩ t i b hb
    by_cases he : t=o.g
    · subst t
      have hb' : o.point i=b := by simpa [productBox] using hb
      exact (congrFun hg i).trans hb'
    · by_cases hl : pointLabel R o.g o.point ∈ B t
      · exact ht ⟨t,he,hl⟩ i b (by simpa [productBox,he,hl] using hb)
      · simp [productBox,he,hl] at hb

theorem product_active_kept (hell : 2≤ell) (o : ProductOccurrence R)
    (x : ProductWord I w) (hm : productMatches R o x) :
    Kept (reportPair R x) o.g := by
  classical
  obtain ⟨hg,ht⟩ := (productMatches_iff R o x).mp hm
  rintro ⟨t,hl,hi⟩
  by_cases he : t=o.g
  · subst t
    exact cycle_succ_ne_self hell _ hi.symm
  · have hlabel : pointLabel R o.g o.point ∈ B t := by
      have hmem := ((R t).report (x t)).1.property
      unfold reportPair at hl
      rw [hg] at hl
      change ((R t).report (x t)).1.val = ((R o.g).report o.point).1.val at hl
      unfold pointLabel
      rw [← hl]
      exact hmem
    let T : Competitor R o.g o.point := ⟨t,he,hlabel⟩
    have ha := ((R t).avoidance (forbiddenSymbol R o.g o.point T) (x t)).mpr
      ⟨o.avoiding T,ht T⟩
    apply ha
    unfold reportPair at hl hi
    rw [hg] at hl hi
    exact Prod.ext (Subtype.ext hl) hi

theorem kept_has_product (x : ProductWord I w) (g : I)
    (hk : Kept (reportPair R x) g) :
    ∃ o : ProductOccurrence R, o.g=g ∧ o.point=x g ∧ productMatches R o x := by
  classical
  have h (t : Competitor R g (x g)) :
      ∃ o : (R t.val).A (forbiddenSymbol R g (x g) t),
        Matches ((R t.val).box (forbiddenSymbol R g (x g) t) o) (x t.val) := by
    apply ((R t.val).avoidance (forbiddenSymbol R g (x g) t) (x t.val)).mp
    intro he
    apply hk
    refine ⟨t.val,?_,?_⟩
    · exact congrArg (fun p : GroupSymbol (B t.val) ell => p.1.val) he
    · exact congrArg (fun p : GroupSymbol (B t.val) ell => p.2) he
  choose f hf using h
  let o : ProductOccurrence R := ⟨g,x g,f⟩
  exact ⟨o,rfl,rfl,(productMatches_iff R o x).mpr ⟨rfl,hf⟩⟩

def productActiveLabels (x : ProductWord I w) : Set L :=
  {a | ∃ o : ProductOccurrence R, productLabel R o=a ∧ productMatches R o x}

theorem activeLabels_reported [Fintype I] (hbound : Fintype.card I<ell)
    (_hell : 2≤ell) (x : ProductWord I w) (a : L) :
    a ∈ productActiveLabels R x ↔ ∃ g : I, (reportPair R x g).1=a := by
  constructor
  · rintro ⟨o,ha,hm⟩
    have hg := ((productMatches_iff R o x).mp hm).1
    refine ⟨o.g,?_⟩
    unfold reportPair
    rw [hg]
    exact ha
  · rintro ⟨g,hg⟩
    obtain ⟨t,ht,hkeep⟩ := kept_label_exists (reportPair R x) hbound g
    obtain ⟨o,ho,hp,hm⟩ := kept_has_product R x t hkeep
    refine ⟨o,?_,hm⟩
    unfold productLabel pointLabel
    rw [hp,ho]
    exact ht.trans hg

theorem product_active_transversal [Fintype I] (hbound : Fintype.card I<ell)
    (hell : 2≤ell) (x : ProductWord I w) :
    Transversal B (productActiveLabels R x) := by
  intro g
  refine ⟨(reportPair R x g).1,((R g).report (x g)).1.property,?_⟩
  exact (activeLabels_reported R hbound hell x _).mpr ⟨g,rfl⟩

theorem product_target_word [Fintype I] (hbound : Fintype.card I<ell)
    (hell : 2≤ell) (hw : 0<w) (D : Set L) (hD : Transversal B D) :
    ∃ x : ProductWord I w, productActiveLabels R x ⊆ D := by
  classical
  choose label hmem hlabel using hD
  have hs (g : I) : ∃ x : Word w, (R g).report x=(⟨label g,hmem g⟩,⟨0,by omega⟩) := by
    obtain ⟨x,hx,_⟩ := (R g).prescribed (⟨label g,hmem g⟩,⟨0,by omega⟩) ⟨0,hw⟩ false
    exact ⟨x,hx⟩
  choose x hx using hs
  refine ⟨x,?_⟩
  intro a ha
  obtain ⟨g,hg⟩ := (activeLabels_reported R hbound hell x a).mp ha
  have he : (reportPair R x g).1 = label g := by
    unfold reportPair
    rw [hx g]
  exact (he.symm.trans hg) ▸ hlabel g

end DoubleCritical.V2.Parity
