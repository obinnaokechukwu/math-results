module

public import DoubleCritical.MarkedOuterLoss
public import DoubleCritical.SimultaneousDegreeMinor
public import DoubleCritical.ExplicitBaseHeadline
public import DoubleCritical.MarkedCoprimeJoinRetention
public import DoubleCritical.ConsecutiveCubeDimensions
import Lean.Elab.Tactic.Omega

/-! One scheduled marked base at any admissible outer dimension.
The same complete marked and edge target list is then used for two
consecutive dimensions; all guarantees survive their coprime joins. -/

@[expose] public section
namespace DoubleCritical

open Cube ProductIsolation

universe u v w z
variable {M : Type u} {V : Type v} {Q : Type w} {Aline : Q→Type z}
variable [Finite M] [Fintype V] [Fintype Q] [DecidableEq Q]
variable [∀ q,Fintype (Aline q)]

theorem marked_base_of_outer_inputs
    (G₀ : SimpleGraph M) (r : Set M→ℕ)
    (J : SimpleGraph V) (e : M↪V) (X : Q→Set V)
    (Nbit : Bool→Set V) (NX : ∀ q,Aline q→Set V)
    (p : ℕ) (hp : 1≤p) (hJ : chi J=10*p)
    (hV : 4*(10*p)≤Fintype.card V)
    (hnb : ∀ b : Bool,18*p≤(Nbit b).ncard)
    (hno : ∀ x : V,¬J.IsUniversal x)
    (hprofile : MarkedProfile G₀ J e r)
    (hcover : ∀ Y : Set M,r Y<chi (G₀.induce Y) → ∃ q,X q=e '' Y)
    (hedge : ∀ x y : V,J.Adj x y → loss J {x,y}=1 → ∃ q,X q={x,y})
    (hbit : IsExtension J Nbit) (hX : ∀ q,IsExtension J (NX q))
    (hcost : ∀ q,chi (deleteVertices (extensionGraph J (NX q))
      (joinVertexSet (X q) (∅ : Set (Aline q))))=chi (deleteVertices J (X q)))
    (n : ℕ) (hn : 3≤n) (hbound : 2*n*Fintype.card Q<2^(n-1)) :
    MarkedCounterexampleAt G₀ (fun Y => min (r Y+1) (chi (G₀.induce Y))) (n*chi J+1) := by
  have hn2 : 2≤n := by omega
  obtain ⟨S,_,hchi,hTarget,hDC⟩ := simultaneous_extension_theorem J X Nbit NX n hbit hX hcost hn2 hbound
  let D := S.builtData J Nbit NX hX
  let i : Fin n := ⟨0,by omega⟩
  have hextra : chi D.simultaneousGraph=chi (copyJoin (I:=Fin n) J)+1 := by
    rw [chi_copyJoin,Fintype.card_fin]
    exact hchi
  have hm := simultaneous_marked_min_profile D G₀ i e r hprofile X hcover hextra (hTarget i)
  obtain ⟨hdegree,hminor⟩ := D.simultaneous_degree_minor p hn hp hJ hV hnb hchi
  have hfinalDC : IsDoubleCritical D.simultaneousGraph := hDC hedge
  have hnoNew : ∀ a : Σ c,S.scheduledAdded Aline c,∃ b : Σ c,S.scheduledAdded Aline c,a≠b :=
    S.scheduled_added_has_other hn2 J Nbit NX hX
  have hnoAll : ∀ x,¬D.simultaneousGraph.IsUniversal x :=
    stable_extension_no_universal (copyJoin J) D.simultaneousNeighborhood
      (copyJoin_no_universal J hno) hnoNew
  have hncomplete : D.simultaneousGraph≠⊤ := by
    intro he
    obtain ⟨x⟩ := hfinalDC.1.nonempty
    exact hnoAll x (SimpleGraph.eq_top_iff_forall_isUniversal.mp he x)
  obtain ⟨s,H,m,hDC',hn',hχ',hno',hd',hminor',hp'⟩ :=
    marked_counterexample_relabel_fin G₀ D.simultaneousGraph
      (extensionMark (A:=Σ c,S.scheduledAdded Aline c) (copyMark i e))
      (fun Y => min (r Y+1) (chi (G₀.induce Y)))
      hfinalDC hncomplete hnoAll hdegree hminor hm
  exact ⟨s,H,m,hDC',hn',hχ'.trans hchi,hno',hd',hminor',hp'⟩

theorem marked_universality_from_outer_inputs
    (G₀ : SimpleGraph M) (r : Set M→ℕ)
    (J : SimpleGraph V) (e : M↪V) (X : Q→Set V)
    (Nbit : Bool→Set V) (NX : ∀ q,Aline q→Set V)
    (p : ℕ) (hp : 1≤p) (hJ : chi J=10*p)
    (hV : 4*(10*p)≤Fintype.card V)
    (hnb : ∀ b : Bool,18*p≤(Nbit b).ncard)
    (hno : ∀ x : V,¬J.IsUniversal x)
    (hprofile : MarkedProfile G₀ J e r)
    (hcover : ∀ Y : Set M,r Y<chi (G₀.induce Y) → ∃ q,X q=e '' Y)
    (hedge : ∀ x y : V,J.Adj x y → loss J {x,y}=1 → ∃ q,X q={x,y})
    (hbit : IsExtension J Nbit) (hX : ∀ q,IsExtension J (NX q))
    (hcost : ∀ q,chi (deleteVertices (extensionGraph J (NX q))
      (joinVertexSet (X q) (∅ : Set (Aline q))))=chi (deleteVertices J (X q))) :
    ∃ w : ℕ,3≤w ∧
      ∀ k : ℕ,(w*chi J+1-1)*((w+1)*chi J+1)≤k →
        MarkedCounterexampleAt G₀ (fun Y => min (r Y+1) (chi (G₀.induce Y))) k := by
  obtain ⟨w,hw,hb,hb'⟩ := exists_consecutive_cube_dimensions_for_targets (Fintype.card Q)
  have ha := marked_base_of_outer_inputs G₀ r J e X Nbit NX p hp hJ hV hnb hno
    hprofile hcover hedge hbit hX hcost w hw hb
  have hwb : 2*(w+1)*Fintype.card Q<2^((w+1)-1) := by
    simpa only [Nat.add_sub_cancel] using hb'
  have hb'' := marked_base_of_outer_inputs G₀ r J e X Nbit NX p hp hJ hV hnb hno
    hprofile hcover hedge hbit hX hcost (w+1) (by omega) hwb
  have hpositive : 0<chi J := by rw [hJ]; omega
  exact ⟨w,hw,marked_counterexample_above_join_threshold G₀ _
    w (chi J) (by omega) hpositive ha hb''⟩

end DoubleCritical
