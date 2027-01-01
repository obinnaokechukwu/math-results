module

public import DoubleCriticalV2.Realization.RootTypeWitnesses
public import DoubleCritical.PhaseSampleSpace
import Lean.Elab.Tactic.Omega

/-! V2 deterministic incidence-copy types, independent of the two sampled
permutation families. Every witness lies in its root's incidence copy. -/

@[expose] public section

namespace DoubleCritical.SpecialForms

open IncidencePlane

universe u

def incidenceCopyType {E : Type u} {m : ℕ} (b : Block E m) : Bool :=
  decide (m/2≤b.1.val)

/-- Six copies per side suffice for the paper's 2s vertex lower bound.
The construction actually has M=4096d copies. -/
def rootTypeCopyIndex {m : ℕ} (hm : 12≤m) (i : Bool) (j : Fin 6) : Fin m :=
  ⟨(if i then m/2+j.val else j.val),by
    cases i with
    | false => change j.val<m; omega
    | true => change m/2+j.val<m; omega⟩

theorem root_type_copy_index_injective {m : ℕ} (hm : 12≤m) (i : Bool) :
    Function.Injective (rootTypeCopyIndex hm i) := by
  intro a b he
  apply Fin.ext
  have hv := congrArg (fun x : Fin m => x.val) he
  cases i with
  | false => exact hv
  | true =>
    change m/2+a.val=m/2+b.val at hv
    omega

theorem root_type_copy_index_value {E : Type u} [Zero E] {m : ℕ}
    (hm : 12≤m) (i : Bool) (j : Fin 6) :
    incidenceCopyType ((rootTypeCopyIndex hm i j,Sum.inl (0,0)) : Block E m)=i := by
  cases i with
  | false =>
    change decide (m/2≤j.val)=false
    have hh : ¬ m/2≤j.val := by omega
    simp [hh]
  | true =>
    change decide (m/2≤m/2+j.val)=true
    exact decide_eq_true (by omega)

theorem incidence_copy_type_card {E : Type u} [Field E] [Fintype E] [DecidableEq E]
    {m d : ℕ} (hm : 12≤m) (hd : 1≤d) (i : Bool) :
    2*(9*3^(d-1))≤((Finset.univ : Finset (Vertices (Block E m) d)).filter
      (fun x => incidenceCopyType x.1=i)).card := by
  let e : (Fin 6 × TernaryWord d) ↪ Vertices (Block E m) d :=
    ⟨fun x => ((rootTypeCopyIndex hm i x.1,Sum.inl (0,0)),x.2),by
      intro x y he
      have hcopy := congrArg (fun v : Vertices (Block E m) d => v.1.1) he
      exact Prod.ext (root_type_copy_index_injective hm i hcopy) (congrArg (fun v : Vertices (Block E m) d => v.2) he)⟩
  have hs : (Finset.univ.map e)⊆((Finset.univ : Finset (Vertices (Block E m) d)).filter
      (fun x => incidenceCopyType x.1=i)) := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,root_type_copy_index_value hm i x.1⟩
  have hcard := Finset.card_le_card hs
  rw [Finset.card_map,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,ternary_word_card hd] at hcard
  omega

variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h)

/-- The V2 random input has no block-bit coordinate. The old
PhaseSamples is used only as an exact deterministic adapter. -/
abbrev RootPhaseSamples (A : SpecialSetCertificate b₀ M C h) :=
  GroupSamples E m d × LocalSamples A

def rootPhaseLift (ω : RootPhaseSamples A) : PhaseSamples A :=
  (ω.1,ω.2,incidenceCopyType)

variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable (hd : 1≤d)

theorem root_phase_witness_type (ω : RootPhaseSamples A)
    (π : Phases (Block E m) d) (n : BinName (3^(d-1))) {v : Vertices (Block E m) d}
    (hv : v∈sampleWitnesses A hc hroom hd (rootPhaseLift A ω) π n) :
    incidenceCopyType v.1=incidenceCopyType π.1 := by
  classical
  let σ := (rootPhaseLift A ω).1
  let e := chosenBijections A hc hroom hd (rootPhaseLift A ω)
  change v∈witnessList hc hroom A σ e π n at hv
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
  rw [witness_vertex_block]
  exact congrArg (fun c : Fin m => decide (m/2≤c.val))
    (witness_block_edge hc hroom σ π n j).1.symm

variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

/-- Assemble the new weaker type certificate for the exact same phase
graph and exact designated witnesses. No probability event is assumed
for types; the remaining three recognition/coverage/missing Conditions
must be obtained separately from the four V2 bad-event estimates. -/
noncomputable def rootSampleTypes (ω : RootPhaseSamples A)
    (H : (sampleGraph A hc hroom hd G hclique (rootPhaseLift A ω)).Conditions
      (3^(d-1)) (9*3^(d-1)) q h)
    (hW : H.witness=sampleWitnesses A hc hroom hd (rootPhaseLift A ω))
    (hd4 : 4≤d) (hm : 12≤m) :
    (sampleGraph A hc hroom hd G hclique (rootPhaseLift A ω)).RootTypes H where
  blockType := incidenceCopyType
  witnessRoot := by
    intro π b
    have hq : 0<(H.witness π b).card := by
      rw [H.witnessCard]
      have hh := H.largeParameters.2
      omega
    obtain ⟨v,hv⟩ := Finset.card_pos.mp hq
    have hv' : v∈sampleWitnesses A hc hroom hd (rootPhaseLift A ω) π b := by
      rw [← hW]
      exact hv
    exact ⟨v,hv,root_phase_witness_type A hc hroom hd ω π b hv'⟩
  eachVertexSpecial := by
    intro x
    obtain ⟨π,ρ,_,hx,_⟩ := A.special_twice hd4 x
    exact ⟨π,hx⟩
  specialAtLeastTwo := by
    have hpow : d-1<(3:ℕ)^(d-1) := Nat.lt_pow_self (n:=d-1) (a:=3) (by decide)
    omega
  typeVerticesAtLeast := incidence_copy_type_card hm hd

end DoubleCritical.SpecialForms
