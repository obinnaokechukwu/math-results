module
public import Erdos1189.ConstructionRoster
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

def constructionLastCoordinate {I:Type*} [DecidableEq I] {Q:I → Type*}
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} (r:ConstructionPattern Q w) :
    ConstructionCoordinate I Q h b :=
  .prime (large (constructionLast r.1))
    (r.2.1 ⟨large (constructionLast r.1),constructionLast_mem r.1⟩)

noncomputable def constructionLabelValue {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} (r:ConstructionPattern Q w) : ℕ :=
  (constructionLabelIndex w (constructionLast r.1) ⟨⟨r.1,rfl⟩,r.2.2⟩).val+1

theorem constructionLabelValue_pos_le {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} (r:ConstructionPattern Q w) :
    0<constructionLabelValue r ∧ constructionLabelValue r≤constructionWstar w (constructionLast r.1) := by
  unfold constructionLabelValue
  have h := (constructionLabelIndex w (constructionLast r.1) ⟨⟨r.1,rfl⟩,r.2.2⟩).isLt
  omega

theorem constructionLabelValue_of_label {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} (j:Fin b) (z:ConstructionLabel w j)
    (tuple:ConstructionTuple Q z.1.val) :
    constructionLabelValue (⟨z.1.val,tuple,z.2⟩:ConstructionPattern Q w) =
      (constructionLabelIndex w j z).val+1 := by
  obtain ⟨⟨A,hA⟩,v⟩:=z
  subst j
  rfl

/-- Pattern row prescriptions in the existence half: positive label on
the last large prime, zero at every other digit. They are actual
symbols of the prime alphabet, not merely natural-number values. -/
noncomputable def constructionPatternPrescription {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ a,DecidableEq (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ}
    (p:ConstructionCoordinate I Q h b → ℕ) (hp:∀ c,0<p c)
    (hlabel:∀ j q,constructionWstar w j < p (.prime (large j) q))
    (r:ConstructionPattern Q w) : Word p :=
  fun c=>if hc:c=constructionLastCoordinate (h:=h) r then
    ⟨constructionLabelValue r,by
      rw [hc]
      exact lt_of_le_of_lt (constructionLabelValue_pos_le r).2 (hlabel _ _)⟩
    else ⟨0,hp c⟩

theorem constructionPatternPrescription_val {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ a,DecidableEq (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ}
    (p:ConstructionCoordinate I Q h b → ℕ) (hp:∀ c,0<p c)
    (hlabel:∀ j q,constructionWstar w j < p (.prime (large j) q))
    (r:ConstructionPattern Q w) (c:ConstructionCoordinate I Q h b) :
    (constructionPatternPrescription p hp hlabel r c).val =
      if c=constructionLastCoordinate r then constructionLabelValue r else 0 := by
  unfold constructionPatternPrescription
  split <;> simp

end Erdos1189
