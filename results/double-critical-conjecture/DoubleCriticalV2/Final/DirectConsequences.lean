module

public import DoubleCriticalV2.Final.DirectBudgets
public import DoubleCritical.AddedDegreeAndMinorBounds
public import DoubleCritical.CliqueMinorMonotonicity
public import DoubleCritical.MarkedCoprimeJoinRetention
public import DoubleCritical.MarkedOuterLossCore
public import DoubleCritical.NoUniversalExtension
public import DoubleCritical.ConstructedSplitIntervalCore

/-! Revised §6–7 post-assembly, conditional on the exact one-cube
extension and its local loss and neighborhood certificates. No old
two-layer simultaneous-extension existence theorem is invoked. -/

@[expose] public section
namespace DoubleCritical.V2

open ProductIsolation ExplicitConstants

universe u v w
variable {V : Type u} [Fintype V]
variable {A : Type v} [Fintype A]
variable {n p : ℕ}
variable (F : SimpleGraph V) (N : A→Set (Fin n×V))
local notation "Old" => copyJoin (I:=Fin n) F
local notation "Exp" => extensionGraph Old N

/-- Apply the unchanged branch-set and degree lemmas to the direct
one-cube extension. Every new vertex may have one exceptional factor;
all remaining slices have at least two-s=18p neighbors. -/
theorem direct_degree_minor (hn : 3≤n) (hp : 1≤p)
    (ht : chi F=10*p) (hV : 40*p≤Fintype.card V)
    (hχ : chi Exp=n*chi F+1)
    (hs : ∀ a : A,∃ i : Fin n,∀ j : Fin n,j≠i →
      18*p≤(addedNeighborSlice N a j).card) :
    (∀ x,chi Exp+1≤((Exp).neighborSet x).ncard) ∧ HasCliqueMinor Exp (chi Exp) := by
  classical
  have hv : 4*(10*p)≤Fintype.card V := by omega
  have ht' : 1≤10*p := by omega
  have hχ' : chi Exp+1=n*(10*p)+2 := by rw [hχ,ht]
  constructor
  · intro x
    cases x with
    | inl x =>
      rcases x with ⟨i,z⟩
      rw [hχ']
      exact (old_degree_margin n (Fintype.card V) (10*p) hn ht' hv).trans
        (old_vertex_neighbor_count F N i z)
    | inr a =>
      obtain ⟨i,hi⟩ := hs a
      have hl := added_neighbor_count_except F N a i (18*p) hi
      rw [hχ',Nat.mul_comm n (10*p)]
      exact (added_degree_margin n p hn hp).trans hl
  · have hl : chi Exp≤(n/2)*Fintype.card V := by
      rw [hχ,ht]
      exact matching_minor_margin n (Fintype.card V) (10*p) hn ht' hv
    exact hasCliqueMinor_mono_order Exp hl (extension_has_matching_minor F N)

omit [Fintype V] [Fintype A] in
/-- The constructed direct extension has no universal vertex if each old
factor has no universal vertex and the added stable type has ≥2 elements.
Both inputs arise from the actual phase graph and free-cell cover. -/
theorem direct_no_universal (hF : ∀ v : V,¬F.IsUniversal v)
    (hA : ∀ a : A,∃ b,a≠b) : ∀ x,¬(Exp).IsUniversal x :=
  stable_extension_no_universal Old N (copyJoin_no_universal F hF) hA

/-- Direct §6 marked base. The strict loss input is an exact local target
certificate supplied by Theorem 2.1 on each deficient marked set; the
other subsets are proved from saturation rather than assumed. -/
theorem direct_marked_base {M : Type w} [Finite M]
    (K : SimpleGraph M) (e : M↪V) (r : Set M→ℕ)
    (i₀ : Fin n) (hn : 3≤n) (hp : 1≤p) (ht : chi F=10*p)
    (hV : 40*p≤Fintype.card V) (hF : ∀ v : V,¬F.IsUniversal v)
    (hA : ∀ a : A,∃ b,a≠b)
    (hOld : MarkedProfile K F e r)
    (hExt : IsExtension Old N)
    (hDC : IsDoubleCritical Exp)
    (hStrict : ∀ X : Set M,r X<chi (K.induce X) →
      loss Exp (extensionMark (A:=A) (copyMark i₀ e) '' X)=r X+1)
    (hSlice : ∀ a : A,∃ i : Fin n,∀ j : Fin n,j≠i →
      18*p≤(addedNeighborSlice N a j).card) :
    MarkedCounterexampleAt K (fun X => min (r X+1) (chi (K.induce X))) (n*chi F+1) := by
  classical
  have hχ : chi Exp=n*chi F+1 := by
    have h := hExt.2.2.2.1
    rw [chi_copyJoin,Fintype.card_fin] at h
    exact h
  have hprofile := extension_marked_min_profile K Old N (copyMark i₀ e) r
    (copyJoin_marked_profile K F i₀ e r hOld) hExt.2.2.2.1 hStrict
  have hno := direct_no_universal F N hF hA
  have hnotop : Exp≠⊤ := by
    intro he
    obtain ⟨x⟩ := hDC.1.nonempty
    exact hno x (SimpleGraph.eq_top_iff_forall_isUniversal.mp he x)
  obtain ⟨hdegree,hminor⟩ := direct_degree_minor F N hn hp ht hV hχ hSlice
  obtain ⟨m,Exp',e',hDC',hn',hχ',hno',hd',hm',hp'⟩ :=
    marked_counterexample_relabel_fin K Exp (extensionMark (A:=A) (copyMark i₀ e))
      (fun X => min (r X+1) (chi (K.induce X))) hDC hnotop hno hdegree hminor hprofile
  exact ⟨m,Exp',e',hDC',hn',hχ'.trans hχ,hno',hd',hm',hp'⟩

/-- The common original F provides the same marked profile at consecutive
direct dimensions. Reuse the exact existing finite coprime join result. -/
theorem direct_marked_threshold {M : Type w} (K : SimpleGraph M) (r : Set M→ℕ)
    (t n : ℕ) (ht : 0<t) (hn : 0<n)
    (ha : MarkedCounterexampleAt K (fun X=>min (r X+1) (chi (K.induce X))) (n*t+1))
    (hb : MarkedCounterexampleAt K (fun X=>min (r X+1) (chi (K.induce X))) ((n+1)*t+1)) :
    ∀ k : ℕ,(n*t+1-1)*((n+1)*t+1)≤k →
      MarkedCounterexampleAt K (fun X=>min (r X+1) (chi (K.induce X))) k :=
  marked_counterexample_above_join_threshold K _ n t hn ht ha hb

/-- The canonical fixed96 direct extension is sufficient for the existing
headline and the split certificate of the very same graph. No unrelated
double-critical graph may replace it. -/
theorem direct96_headline_split (F : SimpleGraph V)
    (N : A→Set (Fin directN96×V))
    (hFchi : chi F=t96)
    (hExt : IsExtension (copyJoin (I:=Fin directN96) F) N)
    (hDC : IsDoubleCritical (extensionGraph (copyJoin (I:=Fin directN96) F) N))
    (hnoF : ∀ v : V,¬F.IsUniversal v)
    (hA : ∀ a : A,∃ b,a≠b)
    (C : Set V) (hC : chi (F.induce C)=3) (hLC : loss F C=1) :
    MainCounterexampleClaim ∧
    ∃ (G : SimpleGraph ((Fin directN96×V)⊕A)),
      G=extensionGraph (copyJoin (I:=Fin directN96) F) N ∧
      IsDoubleCritical G ∧ G≠⊤ ∧ chi G=kStar ∧
      (∀ x,¬G.IsUniversal x) ∧ Split82Certificate G ∧
      ∀ j a b : ℕ,2≤a→2≤b→a+b=kStar+j+1 →
        ((∃ X : Set (Split82ConeType ((Fin directN96×V)⊕A) j),
          a≤chi ((split82ConeGraph G j).induce X) ∧
          b≤chi ((split82ConeGraph G j).induce Xᶜ)) ↔ 3≤a ∧ 3≤b) := by
  classical
  let G := extensionGraph (copyJoin (I:=Fin directN96) F) N
  have hχ : chi G=directN96*chi F+1 := by
    have he := hExt.2.2.2.1
    rw [chi_copyJoin,Fintype.card_fin] at he
    exact he
  have hk : chi G=kStar := by rw [hχ,hFchi]; exact direct96_chromatic_constants.1
  have hno := direct_no_universal F N hnoF hA
  have hn : G≠⊤ := by
    intro he
    obtain ⟨x⟩ := hDC.1.nonempty
    exact hno x (SimpleGraph.eq_top_iff_forall_isUniversal.mp he x)
  have hseed := split82_simultaneous_seed F directN96 N
    (by decide : 2≤directN96) C hC hLC hDC hχ
  refine ⟨headline_of_explicit_base G hDC hk hno,G,rfl,hDC,hn,hk,hno,hseed,?_⟩
  intro j a b ha hb hab
  have hh := split82_iterated_cone G hseed j
  let _ : Finite (Split82ConeType ((Fin directN96×V)⊕A) j) := split82_cone_finite j
  apply split82_certificate_iff _ hh.1 a b ha hb
  rw [hh.2,hk]
  exact hab

end DoubleCritical.V2
