module

public import DoubleCriticalV2.Selector.ParityProductIsolation
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Fintype.Prod

@[expose] public section
namespace DoubleCritical.V2.Parity

open DoubleCritical.Cube

universe u v

variable {I : Type u} {L : Type v} {ell w : ℕ} {B : I → Finset L}
variable (R : ∀ g, GroupReporter (B g) ell w)

/-- The occurrence index is finite: a finite reporting group, a finite
reporting point, and finitely many choosing indices in its competitors. -/
theorem productOccurrence_finite [Fintype I] : Finite (ProductOccurrence R) := by
  classical
  have _ : Fintype (Word w) := by unfold Word; infer_instance
  have hfinite (g : I) (p : Word w) :
      Finite ((t : Competitor R g p) → (R t.val).A (forbiddenSymbol R g p t)) := by
    have _ : Fintype (Competitor R g p) := Fintype.ofFinite _
    have hchoice (t : Competitor R g p) : Fintype ((R t.val).A (forbiddenSymbol R g p t)) :=
      @Fintype.ofFinite _ ((R t.val).finiteA _)
    infer_instance
  let T := Σ g : I, Σ p : Word w, (t : Competitor R g p) → (R t.val).A (forbiddenSymbol R g p t)
  have _ : Finite T := by unfold T; infer_instance
  exact Finite.of_injective
    (fun o : ProductOccurrence R => (⟨o.g,o.point,o.avoiding⟩ : T))
    (by
      intro a b h
      cases a
      cases b
      cases h
      rfl)

variable [Fintype I]

include R in
/-- Flatten the product cube and realize the exact §2.2 interface.
The two possible prescription cases are no bit or one permitted bit. -/
theorem occurrence_selector_from_reporters
    (hbound : Fintype.card I<ell) (hell : 3≤ell) (hmod : ell%4=0) (hw : 0<w) :
    ∃ (A : Type u) (cells : A → Cell (Fintype.card I*w)) (label : A → L),
      Finite A ∧ OccurrenceSelector B cells label := by
  classical
  let n := Fintype.card I*w
  have hcard : Fintype.card (I × Fin w)=n := by simp [n]
  let e : Fin n ≃ I × Fin w := (Fintype.equivFinOfCardEq hcard).symm
  let unflat (x : Word n) : ProductWord I w := fun g i => x (e.symm (g,i))
  let flat (x : ProductWord I w) : Word n := fun i => x (e i).1 (e i).2
  let cell (o : ProductOccurrence R) : Cell n := fun i => productBox R o (e i).1 (e i).2
  have hrt (x : ProductWord I w) : unflat (flat x)=x := by
    funext g i
    simp [unflat,flat]
  have hm (o : ProductOccurrence R) (x : Word n) :
      Matches (cell o) x ↔ productMatches R o (unflat x) := by
    constructor
    · intro h g i b hb
      exact h (e.symm (g,i)) b (by simpa [cell] using hb)
    · intro h i b hb
      have he := h (e i).1 (e i).2 b hb
      change x (e.symm ((e i).1,(e i).2))=b at he
      simpa using he
  have hlabels (x : Word n) :
      activeLabels cell (productLabel R) x = productActiveLabels R (unflat x) := by
    ext a
    constructor
    · rintro ⟨o,ha,hm'⟩
      exact ⟨o,ha,(hm o x).mp hm'⟩
    · rintro ⟨o,ha,hm'⟩
      exact ⟨o,ha,(hm o x).mpr hm'⟩
  refine ⟨ProductOccurrence R,cell,productLabel R,productOccurrence_finite R,?_⟩
  constructor
  · intro x
    rw [hlabels]
    exact product_active_transversal R hbound (by omega) (unflat x)
  · intro D hD
    obtain ⟨x,hx⟩ := product_target_word R hbound (by omega) hw D hD
    refine ⟨flat x,?_⟩
    rw [hlabels,hrt]
    exact hx
  · intro D o p hD ho hp
    cases p with
    | none =>
      let i : Fin w := ⟨0,hw⟩
      let v := (productBox R o o.g i).getD false
      have ha : ∀ b, productBox R o o.g i=some b → v=b := by
        intro b hb
        simp [v,hb]
      obtain ⟨x,hx,_,hlabels',hpriv⟩ :=
        product_isolated_word R hbound hell hmod hw o D hD ho o.g i v ha
      refine ⟨flat x,?_,trivial,?_,?_⟩
      · apply (hm o (flat x)).mpr
        rwa [hrt]
      · rwa [hlabels,hrt]
      · intro o' ho' hl
        apply hpriv o' _ hl
        have he := (hm o' (flat x)).mp ho'
        rwa [hrt] at he
    | some p =>
      let q := (e p.1).1
      let i := (e p.1).2
      have ha : ∀ b, productBox R o q i=some b → p.2=b := hp
      obtain ⟨x,hx,hbit,hlabels',hpriv⟩ :=
        product_isolated_word R hbound hell hmod hw o D hD ho q i p.2 ha
      refine ⟨flat x,?_,hbit,?_,?_⟩
      · apply (hm o (flat x)).mpr
        rwa [hrt]
      · rwa [hlabels,hrt]
      · intro o' ho' hl
        apply hpriv o' _ hl
        have he := (hm o' (flat x)).mp ho'
        rwa [hrt] at he

/-- Manuscript §2.2: from finite nonempty blocks and the local alphabet
capacity, the selector exists on at most b*(6j+2) bits. The cycle is
chosen by the exact least-multiple-of-four rule. -/
theorem occurrence_selector_exists (B : I → Finset L) (b s0 j : ℕ)
    (hI : Fintype.card I≤b) (hblocks : ∀ g, (B g).Nonempty)
    (hsize : ∀ g, (B g).card≤s0) (hcap : s0*(b+4)≤2^j) :
    ∃ (n : ℕ) (A : Type u) (cells : A→Cell n) (label : A→L),
      n≤b*(6*j+2) ∧ Finite A ∧ OccurrenceSelector B cells label := by
  classical
  obtain ⟨R⟩ := group_reporters_of_budget B b s0 j hblocks hsize hcap
  have hlen := cycleLength_bounds b
  obtain ⟨A,cells,label,hfinite,hselector⟩ :=
    occurrence_selector_from_reporters R (hI.trans_lt hlen.1) (by omega)
      hlen.2.2.2 (by omega)
  exact ⟨Fintype.card I*(6*j+2),A,cells,label,Nat.mul_le_mul_right _ hI,hfinite,hselector⟩

end DoubleCritical.V2.Parity
