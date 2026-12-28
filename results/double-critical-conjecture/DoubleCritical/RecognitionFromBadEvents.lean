module

public import DoubleCritical.RecognitionConditions

/-! # Deterministic recognition from the two exact §6.4 bad events.
The first event is not merely a cross-bin intersection: it counts the
32 occupied vertices in a bin, in blocks different from v, sharing a
name with v in some other phase. The second event is a diffuse stable
set of exactly 200 unmarked vertices with at most 31 in any bin.
Excluding these events proves the full recognition condition, without
using any of the subsequent coverage or missing-witness estimates. -/

@[expose] public section

namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K)

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
def sharesOtherPhase (π : P) (v u : V) : Prop :=
    ∃ ρ : P,ρ≠π ∧ ∃ b : B,v∈D.bin ρ b ∧ u∈D.bin ρ b

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
noncomputable def «matches» (π : P) (b : B) (v : V) : Finset V := by
  classical
  exact (D.bin π b).filter (fun u => D.block u≠D.block v ∧ D.sharesOtherPhase π v u)

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
def BadRecognition32 : Prop :=
    ∃ π b v,32≤(D.matches π b v).card

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
def BadDiffuse200 : Prop :=
    ∃ S : Finset V,S.card=200 ∧ Disjoint S D.marks ∧ D.Stable S ∧
      ∀ π b,(S∩D.bin π b).card≤31

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem no_bad_cross_bin (hgood : ¬D.BadRecognition32) {π ρ : P} (hne : π≠ρ) (a b : B) :
    (D.bin π a∩D.bin ρ b).card≤32 := by
  classical
  by_contra hn
  let U := D.bin π a∩D.bin ρ b
  have hU : 33≤U.card := by
    change ¬ U.card ≤ 32 at hn
    omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<U.card by omega)
  have hs : U.erase v⊆D.matches π a v := by
    intro u hu
    have hvu := Finset.mem_erase.mp hu
    have hu' := Finset.mem_inter.mp hvu.2
    have hv' := Finset.mem_inter.mp hv
    have hb : D.block u≠D.block v :=
      fun he=>hvu.1 (D.binAtMostOnePerBlock π a u v hu'.1 hv'.1 he)
    exact Finset.mem_filter.mpr ⟨hu'.1,hb,ρ,Ne.symm hne,b,hv'.2,hu'.2⟩
  have hcard := Finset.card_le_card hs
  rw [Finset.card_erase_of_mem hv] at hcard
  exact hgood ⟨π,a,v,by omega⟩

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem stable_pair_different_blocks (S : Finset V) (hS : D.Stable S)
    {u v : V} (hu : u∈S) (hv : v∈S) (huMark : u∉D.marks) (hne : u≠v) :
    D.block u≠D.block v := by
  intro he
  apply hS u hu v hv
  apply (D.adj_unmarked_pair_iff (fun h=>huMark h.1)).mpr
  refine ⟨hne,?_⟩
  intro π b hbin
  exact hne (D.binAtMostOnePerBlock π b u v hbin.1 hbin.2 he)

omit [Fintype V] [DecidableEq P] [DecidableEq B] in
theorem stable_pair_shares_bin (S : Finset V) (hS : D.Stable S)
    {u v : V} (hu : u∈S) (hv : v∈S) (huMark : u∉D.marks) (hne : u≠v) :
    ∃ ρ b,v∈D.bin ρ b ∧ u∈D.bin ρ b := by
  classical
  by_contra hnom
  apply hS u hu v hv
  apply (D.adj_unmarked_pair_iff (fun h=>huMark h.1)).mpr
  exact ⟨hne,fun ρ b hbin=>hnom ⟨ρ,b,hbin.2,hbin.1⟩⟩

omit [Fintype V] [DecidableEq P] [DecidableEq B] in
theorem stable_anchor_forces_bin (hgood : ¬D.BadRecognition32)
    (S : Finset V) (hS : D.Stable S) (π : P) (b : B)
    (h32 : 32≤((S \ D.marks)∩D.bin π b).card) :
    S⊆D.bin π b := by
  classical
  intro v hv
  by_contra hn
  have hs : (S \ D.marks)∩D.bin π b⊆D.matches π b v := by
    intro u hu
    have hU := Finset.mem_inter.mp hu
    have huS := Finset.mem_sdiff.mp hU.1
    have hne : u≠v := fun he=>hn (he ▸ hU.2)
    have hb := D.stable_pair_different_blocks S hS huS.1 hv huS.2 hne
    obtain ⟨ρ,c,hvc,huc⟩ := D.stable_pair_shares_bin S hS huS.1 hv huS.2 hne
    have hρ : ρ≠π := by
      intro he
      subst ρ
      have hcb : c=b := by
        by_contra hd
        exact Finset.disjoint_left.mp (D.binsDisjoint π c b hd) huc hU.2
      exact hn (hcb ▸ hvc)
    exact Finset.mem_filter.mpr ⟨hU.2,hb,ρ,hρ,c,hvc,huc⟩
  exact hgood ⟨π,b,v,h32.trans (Finset.card_le_card hs)⟩

omit [Fintype V] [DecidableEq P] [DecidableEq B] in
theorem recognize_from_no_bad (hgood : ¬D.BadRecognition32) (hdiffuse : ¬D.BadDiffuse200)
    (S : Finset V) (hS : D.Stable S) (hl : D.large S) :
    ∃! i : P×B,S⊆D.bin i.1 i.2 := by
  classical
  have hlarge : 200≤(S \ D.marks).card := hl
  have hcard : 200≤S.card := hlarge.trans (Finset.card_le_card Finset.sdiff_subset)
  have hanchor : ∃ π b,32≤((S \ D.marks)∩D.bin π b).card := by
    by_contra hn
    obtain ⟨U,hU,hUcard⟩ := Finset.exists_subset_card_eq hlarge
    have hUS : U⊆S := hU.trans Finset.sdiff_subset
    have hUM : Disjoint U D.marks := Finset.disjoint_left.mpr (fun x hx hm=>(Finset.mem_sdiff.mp (hU hx)).2 hm)
    have hstable : D.Stable U := fun x hx y hy=>hS x (hUS hx) y (hUS hy)
    have hsmall (π : P) (b : B) : (U∩D.bin π b).card≤31 := by
      have hsub : U∩D.bin π b⊆(S \ D.marks)∩D.bin π b :=
        fun x hx=>Finset.mem_inter.mpr ⟨hU (Finset.mem_inter.mp hx).1,(Finset.mem_inter.mp hx).2⟩
      have hcards := Finset.card_le_card hsub
      have hlt : ¬32≤((S \ D.marks)∩D.bin π b).card := fun h=>hn ⟨π,b,h⟩
      omega
    exact hdiffuse ⟨U,hUcard,hUM,hstable,hsmall⟩
  obtain ⟨π,b,h32⟩ := hanchor
  have hb := D.stable_anchor_forces_bin hgood S hS π b h32
  refine ⟨(π,b),hb,?_⟩
  intro j hj
  rcases j with ⟨ρ,c⟩
  by_cases hρ : ρ=π
  · subst ρ
    have hc : c=b := by
      by_contra hne
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<S.card by omega)
      exact Finset.disjoint_left.mp (D.binsDisjoint π c b hne) (hj hv) (hb hv)
    exact Prod.ext rfl hc
  · have hsub : S⊆D.bin π b∩D.bin ρ c := fun v hv=>Finset.mem_inter.mpr ⟨hb hv,hj hv⟩
    have hs := Finset.card_le_card hsub
    have hc := D.no_bad_cross_bin hgood (Ne.symm hρ) b c
    omega

end DoubleCritical.PhaseData
