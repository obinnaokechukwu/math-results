module

public import DoubleCritical.Explicit96MainCounterexample
public import DoubleCritical.Criticality
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! The counterexample to the general Erdős–Lovász Tihany assertion is
a consequence of the existing connected noncomplete double-critical
headline. No additional graph construction is used.

Status: independently prepared source-only candidate. This module has not
been kernel-elaborated or axiom-audited and is not part of the verified V1
entry point. No verification or prize eligibility is claimed. -/

@[expose] public section
namespace DoubleCritical

universe u
variable {V : Type u} [Fintype V]

theorem noncomplete_doubleCritical_cliqueFree (G : SimpleGraph V)
    (hDC : IsDoubleCritical G) (hG : G ≠ ⊤) : G.CliqueFree (chi G) := by
  classical
  intro s hs
  have hout : ∃ v : V, v ∉ s := by
    by_contra h
    have hall : (s : Set V) = Set.univ := by
      ext v
      constructor
      · intro _
        exact Set.mem_univ _
      · intro _
        by_contra hv
        exact h ⟨v,hv⟩
    have hc : G.IsClique (Set.univ : Set V) := by
      rw [← hall]
      exact hs.isClique
    exact hG (SimpleGraph.isClique_univ.mp hc)
  obtain ⟨v,hv⟩ := hout
  obtain ⟨C⟩ := colorable_chi (deleteVertices G {v})
  let lift : s → ({v}ᶜ : Set V) := fun x => ⟨x.val,by
    intro hx
    have he : x.val = v := Set.mem_singleton_iff.mp hx
    exact hv (he ▸ x.property)⟩
  let f : s → Fin (chi (deleteVertices G {v})) := fun x => C (lift x)
  have hinj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    by_contra hne
    have ha : (deleteVertices G {v}).Adj (lift x) (lift y) :=
      hs.isClique x.property y.property hne
    exact C.valid ha he
  have hc := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe,Fintype.card_fin,hs.card_eq] at hc
  have hd := (vertexCritical_of_doubleCritical G hDC).2 v
  omega

theorem doubleCritical_no_tihany_split (G : SimpleGraph V)
    (hDC : IsDoubleCritical G) (S : Set V) (hS : 2 ≤ chi (G.induce S)) :
    chi (G.induce Sᶜ) + 2 ≤ chi G := by
  have hnot : G.induce S ≠ ⊥ := by
    intro hbot
    have hcol : (G.induce S).Colorable 1 := SimpleGraph.colorable_one_iff.mpr hbot
    have hb := (chi_le_iff_colorable (G.induce S) 1).mpr hcol
    omega
  obtain ⟨x,y,hxy⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hnot
  have hpair := hDC.2 x.val y.val hxy
  have hsub : Sᶜ ⊆ ({x.val,y.val} : Set V)ᶜ := by
    intro z hz hzpair
    rcases Set.mem_insert_iff.mp hzpair with he|he
    · subst z
      exact hz x.property
    · have he' : z = y.val := Set.mem_singleton_iff.mp he
      subst z
      exact hz y.property
  have hmono := chi_induce_mono G hsub
  change chi (G.induce Sᶜ) ≤ chi (deleteVertices G {x.val,y.val}) at hmono
  omega

/-- A finite counterexample in exactly the complementary induced-set
form of the general Tihany assertion in Erdős Problem 628. -/
theorem erdos_628_counterexample :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (k a b : ℕ),
      G.chromaticNumber = (k : ℕ∞) ∧ G.CliqueFree k ∧
      a ≥ 2 ∧ b ≥ 2 ∧ a + b = k + 1 ∧
      ¬ (∃ S : Set (Fin n),
        (G.induce S).chromaticNumber ≥ (a : ℕ∞) ∧
        (G.induce Sᶜ).chromaticNumber ≥ (b : ℕ∞)) := by
  obtain ⟨n,G,hDC,hG,hchi⟩ := explicit96_main_counterexample.1 kStar (le_refl _)
  have hk : 3 ≤ kStar := by norm_num [kStar]
  have hchrom : G.chromaticNumber = (kStar : ℕ∞) := by
    rw [← natCast_chi G,hchi]
  have hclique : G.CliqueFree kStar := by
    rw [← hchi]
    exact noncomplete_doubleCritical_cliqueFree G hDC hG
  refine ⟨n,G,kStar,2,kStar-1,hchrom,hclique,by decide,by omega,by omega,?_⟩
  rintro ⟨S,ha,hb⟩
  rw [← natCast_chi (G.induce S)] at ha
  rw [← natCast_chi (G.induce Sᶜ)] at hb
  have ha' : 2 ≤ chi (G.induce S) := ENat.natCast_le_natCast.mp ha
  have hb' : kStar-1 ≤ chi (G.induce Sᶜ) := ENat.natCast_le_natCast.mp hb
  have h := doubleCritical_no_tihany_split G hDC S ha'
  omega

/-- The full universally quantified assertion is false, already for
finite vertex types in universe zero. -/
theorem not_erdos_628 :
    ¬ (∀ (W : Type) [Fintype W] (G : SimpleGraph W) (k : ℕ),
      G.chromaticNumber = (k : ℕ∞) → G.CliqueFree k →
      ∀ a b : ℕ, a ≥ 2 → b ≥ 2 → a + b = k + 1 →
      ∃ S : Set W,
        (G.induce S).chromaticNumber ≥ (a : ℕ∞) ∧
        (G.induce Sᶜ).chromaticNumber ≥ (b : ℕ∞)) := by
  intro h
  obtain ⟨n,G,k,a,b,hchrom,hclique,ha,hb,hab,hn⟩ := erdos_628_counterexample
  exact hn (@h (Fin n) inferInstance G k hchrom hclique a b ha hb hab)

end DoubleCritical
