module
public import Erdos1189.DigitModel
public import Mathlib.Data.Finset.Image

@[expose] public section
namespace Erdos1189

variable {ι κ ρ σ : Type*} [DecidableEq σ]

/-- Faithful relabelling of a finite family, even if the ambient row or digit
types differ. The word projection must be onto and every row match equivalent.
The injectivity requirement is only on original active labelled rows. -/
theorem rowCoverable_relabel (p : ι→ℕ) (q : κ→ℕ) (A : ρ→Finset ι) (B : σ→Finset κ)
    (R : Finset ρ) (f : ρ→σ) (g : Word p→Word q) (hg : Function.Surjective g)
    (hf : Set.InjOn f ↑R) (hHit : ∀ r∈R,∀ u v : Word p,
      RowHits A (fun _=>v) r u ↔ RowHits B (fun _=>g v) (f r) (g u))
    (hp : ∀ i,2≤p i) :
    RowCoverable p A R ↔ RowCoverable q B (R.image f) := by
  classical
  constructor
  · rintro ⟨a,ha⟩
    let c : σ→Word q := fun s => if h : ∃ r∈R,f r=s then
      g (a (Classical.choose h)) else g (zeroWord p hp)
    have hc (r : ρ) (hr : r∈R) : c (f r)=g (a r) := by
      have h : ∃ r'∈R,f r'=f r := ⟨r,hr,rfl⟩
      simp only [c,dite_eq_left h]
      have hr' := Classical.choose_spec h
      rw [hf hr'.1 hr hr'.2]
    refine ⟨c,?_⟩
    intro w
    obtain ⟨u,hu⟩ := hg w
    obtain ⟨r,hr,hh⟩ := ha u
    refine ⟨f r,Finset.mem_image.mpr ⟨r,hr,rfl⟩,?_⟩
    have h := (hHit r hr u (a r)).mp hh
    simpa only [RowHits,hu,hc r hr] using h
  · rintro ⟨c,hc⟩
    let a : ρ→Word p := fun r=>Classical.choose (hg (c (f r)))
    have ha (r : ρ) : g (a r)=c (f r) := Classical.choose_spec (hg (c (f r)))
    refine ⟨a,?_⟩
    intro u
    obtain ⟨s,hs,hh⟩ := hc (g u)
    obtain ⟨r,hr,he⟩ := Finset.mem_image.mp hs
    subst s
    refine ⟨r,hr,(hHit r hr u (a r)).mpr ?_⟩
    simpa only [RowHits,ha r] using hh

theorem rowIrreducible_relabel (p : ι→ℕ) (q : κ→ℕ) (A : ρ→Finset ι) (B : σ→Finset κ)
    (R : Finset ρ) (f : ρ→σ) (g : Word p→Word q) (hg : Function.Surjective g)
    (hf : Set.InjOn f ↑R) (hHit : ∀ r∈R,∀ u v : Word p,
      RowHits A (fun _=>v) r u ↔ RowHits B (fun _=>g v) (f r) (g u))
    (hp : ∀ i,2≤p i) :
    RowIrreducible p A R ↔ RowIrreducible q B (R.image f) := by
  classical
  have hC (T : Finset ρ) (hT : T⊆R) : RowCoverable p A T ↔ RowCoverable q B (T.image f) :=
    rowCoverable_relabel p q A B T f g hg (fun _ hx _ hy he=>hf (hT hx) (hT hy) he)
      (fun r hr=>hHit r (hT hr)) hp
  have hIm (T : Finset ρ) (hT : T⊆R) : T.image f=R.image f → T=R := by
    intro he
    apply Finset.Subset.antisymm hT
    intro r hr
    have hfr : f r∈T.image f := by rw [he]; exact Finset.mem_image.mpr ⟨r,hr,rfl⟩
    obtain ⟨s,hs,hfs⟩:=Finset.mem_image.mp hfr
    have hrs := hf (hT hs) hr hfs
    exact hrs ▸ hs
  constructor
  · intro h
    refine ⟨(hC R Finset.Subset.rfl).mp h.1,?_⟩
    intro U hU hCover
    let T := R.filter (fun r=>f r∈U)
    have hT : T⊆R := Finset.filter_subset _ _
    have hImage : T.image f=U := by
      ext s
      constructor
      · rintro hs
        obtain ⟨r,hr,he⟩:=Finset.mem_image.mp hs
        exact he ▸ (Finset.mem_filter.mp hr).2
      · intro hs
        have hs' := (Finset.ssubset_iff_subset_ne.mp hU).1 hs
        obtain ⟨r,hr,he⟩:=Finset.mem_image.mp hs'
        exact Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨hr,he.symm ▸ hs⟩,he⟩
    have hT' : T⊂R := Finset.ssubset_iff_subset_ne.mpr ⟨hT,fun he=>
      (Finset.ssubset_iff_subset_ne.mp hU).2 (by rw [←hImage,he])⟩
    apply h.2 T hT'
    apply (hC T hT).mpr
    rwa [hImage]
  · intro h
    refine ⟨(hC R Finset.Subset.rfl).mpr h.1,?_⟩
    intro T hT hCover
    have hsub := (Finset.ssubset_iff_subset_ne.mp hT).1
    have hT' : T.image f ⊂ R.image f := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.image_subset_image hsub,fun he=>(Finset.ssubset_iff_subset_ne.mp hT).2 (hIm T hsub he)⟩
    exact h.2 _ hT' ((hC T hsub).mp hCover)

end Erdos1189
