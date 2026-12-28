module

public import DoubleCritical.SpecialPhaseData
public import Mathlib.Data.Finset.Prod

/-! # Bins from arbitrary ordinary-vertex palette bijections (§6.2).
The particular bijections will subsequently be sampled independently
conditional on the palettes. This file establishes their deterministic
graph properties for *every* choice of bijections. -/

@[expose] public section

namespace DoubleCritical.SpecialForms

universe u
variable {B : Type u} [Fintype B] [DecidableEq B]
variable {d : ℕ} {b₀ : B} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))} {h : ℕ}
variable (A : SpecialSetCertificate b₀ M C h)

abbrev BinName (p : ℕ) := Fin 9×Fin p

noncomputable def ordinarySet (π : Phases B d) (b : B) : Finset (TernaryWord d) := by
  classical
  exact Finset.univ.filter (fun x=>(b,x)∉A.special π)

omit [Fintype B] in
theorem ordinary_mem (π : Phases B d) (b : B) (x : TernaryWord d) :
    x∈ordinarySet A π b ↔ (b,x)∉A.special π := by
  classical
  simp [ordinarySet]

theorem ternary_word_card (hd : 1≤d) :
    Fintype.card (TernaryWord d)=3*3^(d-1) := by
  rw [Fintype.card_fun,Fintype.card_fin,ternary_card,← pow_succ']
  congr 1
  omega

omit [Fintype B] in
theorem ordinary_card (hd : 1≤d) (π : Phases B d) (b : B) :
    (ordinarySet A π b).card=if b=π.1 then 2*3^(d-1) else 3*3^(d-1) := by
  classical
  by_cases hb:b=π.1
  · have he : ordinarySet A π b=Finset.univ \ A.localSet b π.2 := by
      ext x
      rw [ordinary_mem,Finset.mem_sdiff,SpecialSetCertificate.special,global_membership]
      simp [hb]
    rw [he,ite_eq_left hb,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,ternary_word_card hd,A.localSize]
    omega
  · have he : ordinarySet A π b=Finset.univ := by
      ext x
      rw [ordinary_mem,SpecialSetCertificate.special,global_membership]
      simp [hb]
    rw [he,ite_eq_right hb,Finset.card_univ,ternary_word_card hd]

def paletteNames (p : ℕ) (G : Finset (Fin 9)) : Finset (BinName p) :=
    G.product Finset.univ

theorem palette_names_card (p : ℕ) (G : Finset (Fin 9)) :
    (paletteNames p G).card=G.card*p := by simp [paletteNames,Finset.card_product]

variable (palettes : Phases B d→B→Finset (BinName (3^(d-1))))

abbrev Bijections (A : SpecialSetCertificate b₀ M C h) (palettes : Phases B d→B→Finset (BinName (3^(d-1)))) :=
    ∀ π b,(ordinarySet A π b) ≃ (palettes π b)

noncomputable def chooseBijections (hd : 1≤d)
    (hpalettes : ∀ π b,(palettes π b).card=if b=π.1 then
      2*3^(d-1) else 3*3^(d-1)) :
    Bijections A palettes :=
  fun π b=>Fintype.equivOfCardEq (by
    rw [Fintype.card_coe,Fintype.card_coe,ordinary_card A hd,hpalettes])

variable (e : Bijections A palettes)

noncomputable def packedBin (π : Phases B d) (n : BinName (3^(d-1))) : Finset (Vertices B d) := by
  classical
  exact Finset.univ.filter (fun v => ∃ x : ordinarySet A π v.1,x.val=v.2 ∧ (e π v.1 x).val=n)

theorem mem_packedBin (π : Phases B d) (n : BinName (3^(d-1))) (v : Vertices B d) :
    v∈packedBin A palettes e π n ↔ ∃ x : ordinarySet A π v.1,x.val=v.2 ∧ (e π v.1 x).val=n := by
  classical
  simp [packedBin]

theorem packed_bin_ordinary {π : Phases B d} {n : BinName (3^(d-1))} {v : Vertices B d}
    (hv : v∈packedBin A palettes e π n) : v∉A.special π := by
  obtain ⟨x,hx,_⟩ := (mem_packedBin A palettes e π n v).mp hv
  exact (ordinary_mem A π v.1 v.2).mp (hx ▸ x.property)

theorem packed_bin_palette {π : Phases B d} {n : BinName (3^(d-1))} {v : Vertices B d}
    (hv : v∈packedBin A palettes e π n) : n∈palettes π v.1 := by
  obtain ⟨x,_,he⟩ := (mem_packedBin A palettes e π n v).mp hv
  have hmem := (e π v.1 x).property
  rw [he] at hmem
  exact hmem

theorem packed_bin_local_injective (π : Phases B d) (n : BinName (3^(d-1)))
    {v w : Vertices B d} (hv : v∈packedBin A palettes e π n)
    (hw : w∈packedBin A palettes e π n) (he : v.1=w.1) : v=w := by
  rcases v with ⟨b,x⟩
  rcases w with ⟨c,y⟩
  change b=c at he
  subst c
  obtain ⟨u,hu,hu'⟩ := (mem_packedBin A palettes e π n (b,x)).mp hv
  obtain ⟨z,hz,hz'⟩ := (mem_packedBin A palettes e π n (b,y)).mp hw
  have heq := congrArg Subtype.val ((e π b).injective (Subtype.ext (hu'.trans hz'.symm)))
  exact Prod.ext rfl (hu.symm.trans (heq.trans hz))

theorem packed_bin_names_disjoint (π : Phases B d) {n n' : BinName (3^(d-1))}
    (hne : n≠n') : Disjoint (packedBin A palettes e π n) (packedBin A palettes e π n') := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨u,hu,hu'⟩ := (mem_packedBin A palettes e π n v).mp hv
  obtain ⟨z,hz,hz'⟩ := (mem_packedBin A palettes e π n' v).mp hw
  have he : u=z := Subtype.ext (hu.trans hz.symm)
  exact hne (hu'.symm.trans (he.symm ▸ hz'))

theorem packed_partition (π : Phases B d) (v : Vertices B d) :
    v∈A.special π ∨ ∃ n,v∈packedBin A palettes e π n := by
  classical
  by_cases hv:v∈A.special π
  · exact Or.inl hv
  · let x : ordinarySet A π v.1 := ⟨v.2,(ordinary_mem A π v.1 v.2).mpr hv⟩
    exact Or.inr ⟨(e π v.1 x).val,(mem_packedBin A palettes e π _ v).mpr ⟨x,rfl,rfl⟩⟩

noncomputable def packedBijections : SpecialSetCertificate.BinPacking A (BinName (3^(d-1))) where
  bin:=packedBin A palettes e
  onePerBlock:=fun π n _ _ hv hw he => packed_bin_local_injective A palettes e π n hv hw he
  specialDisjoint:=fun _ _=>Finset.disjoint_left.mpr (fun _ hs hb=>packed_bin_ordinary A palettes e hb hs)
  binDisjoint:=fun π _ _ hn=>packed_bin_names_disjoint A palettes e π hn
  covers:=packed_partition A palettes e

/-- A vertex with any fixed name in a block's palette is the inverse of
that name under the actual independently chosen bijection. -/
noncomputable def namedVertex (π : Phases B d) (b : B) (n : BinName (3^(d-1)))
    (hn : n∈palettes π b) : Vertices B d :=
    (b,((e π b).symm ⟨n,hn⟩).val)

theorem namedVertex_in_bin (π : Phases B d) (b : B) (n : BinName (3^(d-1))) (hn : n∈palettes π b) :
    namedVertex A palettes e π b n hn∈packedBin A palettes e π n := by
  let x := (e π b).symm ⟨n,hn⟩
  refine (mem_packedBin A palettes e π n _).mpr ⟨x,rfl,?_⟩
  change ((e π b) x).val=n
  exact congrArg Subtype.val ((e π b).apply_symm_apply ⟨n,hn⟩)

/-- Palette disjointness forces non-overlap in any packed bin across
the two blocks, independently of all bijections. -/
theorem palette_disjoint_no_common_bin (π : Phases B d) {v w : Vertices B d}
    (hd : Disjoint (palettes π v.1) (palettes π w.1)) (n : BinName (3^(d-1))) :
    ¬(v∈packedBin A palettes e π n ∧ w∈packedBin A palettes e π n) := by
  intro hmem
  exact Finset.disjoint_left.mp hd (packed_bin_palette A palettes e hmem.1) (packed_bin_palette A palettes e hmem.2)

end DoubleCritical.SpecialForms
