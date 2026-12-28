module

public import DoubleCritical.SimultaneousExtensionTheorem
public import DoubleCritical.NoUniversalExtension
public import DoubleCritical.AppendixAConstants

/-! # Exact Appendix A outer base to headline reduction.
The numerical d=96, R=2^90, w=2^10 choices and target list budget
are the actual manuscript constants. Once the old joined graph and
each local target extension are established, the concrete simultaneous
extension theorem constructs the kStar base. Its lack of universal
vertices follows from old nonneighbors and at least two cells.
This does not assume the desired final graph exists. -/

@[expose] public section

namespace DoubleCritical.Cube.TargetSchedule

open DoubleCritical

universe u v w
variable {Q : Type u} [Fintype Q] [DecidableEq Q]
variable {V : Type v} [Fintype V] [DecidableEq V]
variable {Aline : Q→Type w} [∀ q,Fintype (Aline q)]
variable {n : ℕ} (S : TargetSchedule Q n)

noncomputable def cellWords (c : CellIndex S) : Finset (Word n) := by
  classical
  exact Finset.univ.filter (Matches (S.scheduledCell c))

omit [Fintype Q] [DecidableEq Q] in
theorem cellWords_card_bound (c : CellIndex S) : (S.cellWords c).card≤2 := by
  classical
  cases c with
  | inl a =>
    let T := Finset.univ.image (DoubleCritical.Cube.lineWord a.1 (S.lineWord a))
    have hs : S.cellWords (Sum.inl a)⊆T := by
      intro x hx
      have hm : Matches (line a.1 (S.lineWord a)) x := (Finset.mem_filter.mp hx).2
      exact Finset.mem_image.mpr ⟨x a.1,Finset.mem_univ _,(matches_lineWord a.1 (S.lineWord a) x hm).symm⟩
    have ht : T.card=2 := by
      rw [show T=Finset.univ.image (DoubleCritical.Cube.lineWord a.1 (S.lineWord a)) from rfl,
        Finset.card_image_of_injective _ (lineWord_injective a.1 (S.lineWord a)),Finset.card_univ,Fintype.card_bool]
    exact (Finset.card_le_card hs).trans ht.le
  | inr a =>
    have hs : S.cellWords (Sum.inr a)⊆{a.val} := by
      intro x hx
      exact Finset.mem_singleton.mpr ((matches_point_iff a.val x).mp (Finset.mem_filter.mp hx).2)
    exact (Finset.card_le_card hs).trans (by simp)

omit [DecidableEq Q] in
theorem cellWords_cover (x : Word n) : ∃ c : CellIndex S,x∈S.cellWords c := by
  classical
  obtain ⟨c,hc⟩ := S.scheduled_cover x
  exact ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩

omit [Fintype V] [DecidableEq V] [(q : Q) → Fintype (Aline q)] [DecidableEq Q] in
theorem scheduled_added_has_other (hn : 2≤n)
    (J : SimpleGraph V) (Nbit : Bool→Set V) (NX : ∀ q,Aline q→Set V)
    (hX : ∀ q,IsExtension J (NX q)) (a : Σ c,S.scheduledAdded Aline c) :
    ∃ b : Σ c,S.scheduledAdded Aline c,a≠b := by
  classical
  have hword : 2<Fintype.card (Word n) := by
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact (by decide : 2<2^2).trans_le (Nat.pow_le_pow_right (by decide) hn)
  obtain ⟨c,hc⟩ := nontrivial_cells_of_cover S.cellWords S.cellWords_card_bound S.cellWords_cover hword a.1
  obtain ⟨b⟩ := (S.builtData J Nbit NX hX).nonempty c
  exact ⟨⟨c,b⟩,fun he=>hc (congrArg Sigma.fst he)⟩

end DoubleCritical.Cube.TargetSchedule

namespace DoubleCritical

open Cube ProductIsolation ExplicitConstants

universe u v w
variable {Q : Type u} [Fintype Q] [DecidableEq Q]
variable {V : Type v} [Fintype V] [DecidableEq V]
variable {Aline : Q→Type w} [∀ q,Fintype (Aline q)]

omit [DecidableEq V] in
theorem headline_of_exact_outer_inputs (J : SimpleGraph V)
    (X : Q→Set V) (Nbit : Bool→Set V) (NX : ∀ q,Aline q→Set V)
    (hJ : chi J=R96*t96)
    (hno : ∀ x : V,¬J.IsUniversal x)
    (hbit : IsExtension J Nbit)
    (hX : ∀ q,IsExtension J (NX q))
    (hcost : ∀ q,chi (deleteVertices (extensionGraph J (NX q)) (joinVertexSet (X q) (∅:Set (Aline q))))=
      chi (deleteVertices J (X q)))
    (hcount : Fintype.card Q≤(R96*n96)^2+8)
    (hlist : ∀ x y : V,J.Adj x y → loss J {x,y}=1 → ∃ q,X q={x,y}) :
    MainCounterexampleClaim := by
  classical
  have hw : 2≤w96 := by decide
  have hb : 2*w96*Fintype.card Q<2^(w96-1) := appendixA_line_budget _ hcount
  obtain ⟨S,hExt,hχ,_,hDC⟩ := simultaneous_extension_theorem J X Nbit NX w96 hbit hX hcost hw hb
  let D := S.builtData J Nbit NX hX
  have hbase : chi D.simultaneousGraph=kStar := by
    change chi D.simultaneousGraph=w96*chi J+1 at hχ
    rw [hχ,hJ,← Nat.mul_assoc]
    exact exact_k_star.1
  have hnoNew : ∀ a : Σ c,S.scheduledAdded Aline c,∃ b,a≠b :=
    S.scheduled_added_has_other hw J Nbit NX hX
  have hnoAll : ∀ v,¬D.simultaneousGraph.IsUniversal v :=
    stable_extension_no_universal (copyJoin J) D.simultaneousNeighborhood
      (copyJoin_no_universal J hno) hnoNew
  exact headline_of_explicit_base D.simultaneousGraph (hDC hlist) hbase hnoAll

end DoubleCritical
