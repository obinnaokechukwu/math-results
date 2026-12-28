module

public import DoubleCritical.CoprimeJoins
public import DoubleCritical.MarkedJoinPreservation
public import DoubleCritical.JoinDegreeTransport
public import DoubleCritical.JoinMinorTransport
public import DoubleCritical.GraphIsoUniversalityRetention
import Lean.Elab.Tactic.Omega

/-! Coprime extension dimensions retain the full marked universality
conclusion under every positive combination, not merely noncompleteness
and absence of universal vertices. -/

@[expose] public section
namespace DoubleCritical

universe u
variable {L : Type u}

def MarkedCounterexampleAt (K : SimpleGraph L) (r : Set L→ℕ) (k : ℕ) : Prop :=
  ∃ n : ℕ,∃ G : SimpleGraph (Fin n),∃ e : L↪Fin n,
    IsDoubleCritical G ∧ G≠⊤ ∧ chi G=k ∧
    (∀ x : Fin n,¬G.IsUniversal x) ∧
    (∀ x : Fin n,chi G+1≤(G.neighborSet x).ncard) ∧
    HasCliqueMinor G (chi G) ∧ MarkedProfile K G e r

theorem marked_counterexample_join (K : SimpleGraph L) (r : Set L→ℕ) {a b : ℕ}
    (ha : MarkedCounterexampleAt K r a) (hb : MarkedCounterexampleAt K r b) :
    MarkedCounterexampleAt K r (a+b) := by
  obtain ⟨n,G,e,hDCG,hnG,hGa,hnoG,hdG,hmG,hpG⟩ := ha
  obtain ⟨m,H,_,hDCH,_,hHb,hnoH,hdH,hmH,_⟩ := hb
  have hDC := doubleCritical_join G H hDCG hDCH
  have hn : join G H≠⊤ := fun h => hnG ((join_complete_iff G H).mp h).1
  have hk : chi (join G H)=a+b := by rw [chi_join,hGa,hHb]
  have hno : ∀ x : Fin n⊕Fin m,¬(join G H).IsUniversal x := by
    intro x
    cases x with
    | inl x => exact fun hu => hnoG x ((join_universal_left G H x).mp hu)
    | inr x => exact fun hu => hnoH x ((join_universal_right G H x).mp hu)
  have hd := degree_margin_join G H hdG hdH
  have hm : HasCliqueMinor (join G H) (chi (join G H)) := by
    rw [chi_join]
    exact hasCliqueMinor_join G H hmG hmH
  have hp := marked_profile_join_left K G H e r hpG
  obtain ⟨s,J,e',hDC',hn',hchi',hno',hd',hm',hp'⟩ :=
    marked_counterexample_relabel_fin K (join G H) (markInJoin e) r hDC hn hno hd hm hp
  exact ⟨s,J,e',hDC',hn',hchi'.trans hk,hno',hd',hm',hp'⟩

theorem marked_counterexample_positive_multiples
    (K : SimpleGraph L) (r : Set L→ℕ) (a : ℕ) (ha : MarkedCounterexampleAt K r a) :
    ∀ n : ℕ,MarkedCounterexampleAt K r ((n+1)*a) := by
  intro n
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    have he := marked_counterexample_join K r ih ha
    simpa only [Nat.succ_eq_add_one,Nat.add_mul,one_mul] using he

theorem marked_counterexample_nontrivial_combination
    (K : SimpleGraph L) (r : Set L→ℕ) (a b i j : ℕ)
    (ha : MarkedCounterexampleAt K r a) (hb : MarkedCounterexampleAt K r b)
    (hij : 0 < (i + j)) : MarkedCounterexampleAt K r (i*a+j*b) := by
  cases i with
  | zero =>
    cases j with
    | zero => omega
    | succ j => simpa only [Nat.zero_mul,Nat.zero_add,Nat.succ_eq_add_one] using
        marked_counterexample_positive_multiples K r b hb j
  | succ i =>
    cases j with
    | zero => simpa only [Nat.zero_mul,Nat.add_zero,Nat.succ_eq_add_one] using
        marked_counterexample_positive_multiples K r a ha i
    | succ j => exact marked_counterexample_join K r (marked_counterexample_positive_multiples K r a ha i) (marked_counterexample_positive_multiples K r b hb j)

theorem marked_counterexample_above_join_threshold
    (K : SimpleGraph L) (r : Set L→ℕ) (w T : ℕ) (hw : 0<w) (hT : 0<T)
    (ha : MarkedCounterexampleAt K r (w*T+1))
    (hb : MarkedCounterexampleAt K r ((w+1)*T+1)) :
    ∀ k : ℕ,(w*T+1-1)*((w+1)*T+1)≤k → MarkedCounterexampleAt K r k := by
  intro k hk
  obtain ⟨i,j,hij⟩ := consecutive_dimensions_representation w T k hk
  have hp : 0<(w*T+1-1)*((w+1)*T+1) := by
    rw [Nat.add_sub_cancel]
    exact Nat.mul_pos (Nat.mul_pos hw hT) (Nat.zero_lt_succ _)
  have hpos : 0 < (i + j) := by
    by_contra hn
    have hi : i=0 := by omega
    have hj : j=0 := by omega
    simp [hi,hj] at hij
    omega
  rw [←hij]
  exact marked_counterexample_nontrivial_combination K r _ _ i j ha hb hpos

end DoubleCritical
