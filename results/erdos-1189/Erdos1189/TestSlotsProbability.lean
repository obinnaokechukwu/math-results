module
public import Erdos1189.TestCandidateRoster
public import Erdos1189.SlotDeficit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Lower bound on the total original row-event masses from the
single common exceptional event. Positive mass draws outside it
have some actual candidate hit. No law is conditioned on goodness. -/
theorem original_sample_hit_lower {Z R:Type*} [Fintype Z] [Fintype R]
    (mass:Z → ℝ) (hm:∀ z,0≤mass z) (ht:∑ z,mass z=1)
    (bad:Z → Prop) (hit:R → Z → Prop) (ε:ℝ)
    (hbad:(∑ z:Z,if bad z then mass z else 0)≤ε)
    (hcover:∀ z,0<mass z → ¬bad z → ∃ r,hit r z) :
    1-ε≤∑ r:R,∑ z:Z,if hit r z then mass z else 0 := by
  have hl:∀ z:Z,mass z≤(if bad z then mass z else 0)+∑ r:R,if hit r z then mass z else 0 := by
    intro z
    have hnon:∀ r,0≤(if hit r z then mass z else 0):=by
      intro r
      split <;> simp [hm z]
    have hsum:0≤∑ r:R,if hit r z then mass z else 0:=Finset.sum_nonneg (fun r _=>hnon r)
    by_cases hb:bad z
    · rw [ite_eq_left hb]
      linarith
    · rw [ite_eq_right hb,zero_add]
      by_cases hp:0<mass z
      · obtain ⟨r,hr⟩:=hcover z hp hb
        have hh:(if hit r z then mass z else 0)≤∑ r:R,if hit r z then mass z else 0 :=
          Finset.single_le_sum (f:=fun r:R=>if hit r z then mass z else 0)
            (fun r _=>hnon r) (Finset.mem_univ r)
        simpa [hr] using hh
      · exact (le_of_not_gt hp).trans hsum
  have hs:=Finset.sum_le_sum (fun z (_:z∈(Finset.univ:Finset Z))=>hl z)
  rw [ht,Finset.sum_add_distrib,Finset.sum_comm (s:=(Finset.univ:Finset Z)) (t:=(Finset.univ:Finset R))] at hs
  linarith

/-- The actual full label×small-tuple roster's total allowance and
one-common-event lower bound force the final alphabet's exact size,
and preclude every missing/nonsole candidate. This is precisely (hit),
including its arithmetic deficit argument. -/
theorem original_test_slots_forced {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ i,Fintype (Q i)] {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    (w:ConstructionType large u x → ℕ) (i:Fin b)
    (hQ:∀ j,0<Fintype.card (Q j)) (X:ℝ) (hX:2≤X)
    (a:ℕ) (ha:0<a) (hax:(a:ℝ)≤X) (hW:constructionWstar w i≤a)
    (hnx:∀ z:TestCandidate (Q:=Q) w i,
      (Fintype.card (SmallTypeTuple (Q:=Q) z.1.1.val):ℝ)≤X)
    {Z:Type*} [Fintype Z] (mass:Z → ℝ) (hm:∀ z,0≤mass z) (ht:∑ z,mass z=1)
    (bad:Z → Prop) (hit:TestCandidate (Q:=Q) w i → Z → Prop)
    (defective:TestCandidate (Q:=Q) w i → Prop)
    (hbad:(∑ z:Z,if bad z then mass z else 0)≤X⁻¹^4)
    (hcover:∀ z,0<mass z → ¬bad z → ∃ r,hit r z)
    (hcap:∀ r,(∑ z:Z,if hit r z then mass z else 0)≤
      1/((a:ℝ)*(Fintype.card (SmallTypeTuple (Q:=Q) r.1.1.val):ℝ)))
    (hhalf:∀ r,defective r →
      (∑ z:Z,if hit r z then mass z else 0)≤
        1/(2*(a:ℝ)*(Fintype.card (SmallTypeTuple (Q:=Q) r.1.1.val):ℝ))) :
    a=constructionWstar w i ∧ ∀ r,¬defective r := by
  let n:TestCandidate (Q:=Q) w i → ℝ:=fun r=>
    Fintype.card (SmallTypeTuple (Q:=Q) r.1.1.val)
  let M:TestCandidate (Q:=Q) w i → ℝ:=fun r=>∑ z:Z,if hit r z then mass z else 0
  have hLower:1-X⁻¹^4≤∑ r,M r:=original_sample_hit_lower mass hm ht bad hit _ hbad hcover
  have haR:0<(a:ℝ):=by exact_mod_cast ha
  have hn (r:TestCandidate (Q:=Q) w i):0<n r:=by
    unfold n
    exact_mod_cast (show 0<Fintype.card (SmallTypeTuple (Q:=Q) r.1.1.val) by
      rw [smallTypeTuple_card]
      exact Finset.prod_pos (fun j _=>hQ j))
  have htotal:(∑ r:TestCandidate (Q:=Q) w i,1/((a:ℝ)*n r))=
      (constructionWstar w i:ℝ)/(a:ℝ):=testCandidate_total_allowance w i hQ (a:ℝ) haR
  have hUpper:∑ r,M r≤(constructionWstar w i:ℝ)/(a:ℝ):=
    (Finset.sum_le_sum (fun r _=>hcap r)).trans_eq htotal
  have hForce:=slot_count_forced hX ha hW hax (hLower.trans hUpper)
  refine ⟨hForce,?_⟩
  have htot:∑ r:TestCandidate (Q:=Q) w i,1/((a:ℝ)*n r)≤1:=by
    rw [htotal,←hForce]
    simp [ne_of_gt haR]
  have hAll:=slot_all_allowances_forced X hX (a:ℝ) haR hax n hn hnx M hcap htot hLower
  exact fun r hr=>not_le_of_gt (hAll r) (hhalf r hr)

end Erdos1189
