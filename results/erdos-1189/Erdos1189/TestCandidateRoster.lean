module
public import Erdos1189.ActualEarlierChoice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Actual small-bin portion of a type. -/
noncomputable def smallTypeBins {I:Type*} [DecidableEq I] {b:ℕ}
    {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ} (A:ConstructionType large u x) : Finset I :=
  A.val.filter (fun i=>∀ j:Fin b,large j≠i)

abbrev SmallTypeTuple {I:Type*} [DecidableEq I] {Q:I → Type*} {b:ℕ}
    {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ} (A:ConstructionType large u x) :=
  ∀ i:↥(smallTypeBins A),Q i.val

/-- Exact label × small-tuple roster for test i; every type/copy label
is repeated once for each actual choice of small primes. -/
abbrev TestCandidate {I:Type*} [DecidableEq I] {Q:I → Type*} {b:ℕ}
    {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    (w:ConstructionType large u x → ℕ) (i:Fin b) :=
  Σ z:ConstructionLabel w i,SmallTypeTuple (Q:=Q) z.1.val

/-- The label and small tuple complete to a genuine pattern row using
the chosen large prime of each bin. If no large prime is selected,
a fixed dummy is filled; such a candidate can never be fully fixed
and has zero hit event. -/
noncomputable def testCandidateRow {I:Type*} [DecidableEq I] {Q:I → Type*}
    {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} {i:Fin b}
    (choice:∀ a,Option (Q a)) (dummy:∀ a,Q a)
    (z:TestCandidate (Q:=Q) w i) : ConstructionPattern Q w :=
  ⟨z.1.1.val,(fun a=>if ha:a.val∈smallTypeBins z.1.1.val then z.2 ⟨a.val,ha⟩
    else (choice a.val).getD (dummy a.val)),z.1.2⟩

/-- Every actual fully fixed large tuple ending at i occurs among the
label × small-tuple candidates. The chosen prime condition here is
supplied by the actual restriction relation on fixed coordinates. -/
theorem testCandidateRow_complete {I:Type*} [DecidableEq I] {Q:I → Type*}
    {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} (i:Fin b)
    (choice:∀ a,Option (Q a)) (dummy:∀ a,Q a)
    (r:ConstructionPattern Q w) (hr:constructionLast r.1=i)
    (hfixed:∀ a:↥r.1.val,a.val∉smallTypeBins r.1 → choice a.val=some (r.2.1 a)) :
    ∃ z:TestCandidate (Q:=Q) w i,testCandidateRow choice dummy z=r := by
  let z:TestCandidate (Q:=Q) w i:=
    ⟨⟨⟨r.1,hr⟩,r.2.2⟩,(fun a=>r.2.1 ⟨a.val,(Finset.mem_filter.mp a.property).1⟩)⟩
  refine ⟨z,?_⟩
  unfold testCandidateRow
  have he:(fun a:↥r.1.val=>if ha:a.val∈smallTypeBins r.1 then z.2 ⟨a.val,ha⟩
    else (choice a.val).getD (dummy a.val))=r.2.1 := by
    funext a
    by_cases ha:a.val∈smallTypeBins r.1
    · rw [dite_eq_left ha]
    · rw [dite_eq_right ha,hfixed a ha]
      rfl
  exact Sigma.ext rfl (heq_of_eq (Prod.ext he rfl))

/-- The small tuple count is precisely n(A_s), product of actual
prime roster sizes over the small bins of the type. -/
theorem smallTypeTuple_card {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,Fintype (Q a)] {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    (A:ConstructionType large u x) :
    Fintype.card (SmallTypeTuple (Q:=Q) A)=∏ a∈smallTypeBins A,Fintype.card (Q a) := by
  rw [Fintype.card_pi]
  exact Finset.prod_coe_sort (smallTypeBins A) (fun a:I=>Fintype.card (Q a))

/-- Exact total allowance in (hit), on the full real label × small
tuple roster, including a missing row's zero event and any impossible
large tuple as zero. The sum of 1/(a*n(A_s)) is W_i^*/a. -/
theorem testCandidate_total_allowance {I:Type*} [Fintype I] [DecidableEq I] {Q:I → Type*}
    [∀ a,Fintype (Q a)] {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    (w:ConstructionType large u x → ℕ) (i:Fin b)
    (hQ:∀ a,0<Fintype.card (Q a)) (a:ℝ) (ha:0<a) :
    (∑ z:TestCandidate (Q:=Q) w i,
      1/(a*(Fintype.card (SmallTypeTuple (Q:=Q) z.1.1.val):ℝ)))=
      (constructionWstar w i:ℝ)/a := by
  rw [Fintype.sum_sigma]
  have hterm (z:ConstructionLabel w i):
      (∑ _v:SmallTypeTuple (Q:=Q) z.1.val,
      1/(a*(Fintype.card (SmallTypeTuple (Q:=Q) z.1.val):ℝ)))=1/a := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hp:0<Fintype.card (SmallTypeTuple (Q:=Q) z.1.val):=by
      rw [smallTypeTuple_card]
      exact Finset.prod_pos (fun i _=>hQ i)
    have hpr:0<(Fintype.card (SmallTypeTuple (Q:=Q) z.1.val):ℝ):=by exact_mod_cast hp
    field_simp
  simp only [hterm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,constructionWstar]
  ring

end Erdos1189
