module
public import Erdos1189.FiniteEventMass
public import Erdos1189.FreeSupportWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Finite cover estimate with an explicit roster of bad events. -/
theorem finiteEventMass_cover {I R:Type*} [Fintype I] [DecidableEq I] {A:I → Type*}
    [∀ i,Fintype (A i)] (μ:∀ i,A i → ℝ) (hμ:∀ i x,0≤μ i x)
    (P Q:(∀ i,A i) → Prop) (T:Finset R) (H:R → (∀ i,A i) → Prop)
    (hcover:∀ w,P w → Q w ∨ ∃ r∈T,H r w) :
    finiteEventMass μ P≤finiteEventMass μ Q+∑ r∈T,finiteEventMass μ (H r) := by
  unfold finiteEventMass
  rw [Finset.sum_comm,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  let m:=finiteProductMass μ w
  have hm:0≤m:=finiteProductMass_nonneg μ hμ w
  have hR (r:R):0≤(if H r w then m else 0):=by
    split <;> simp [hm]
  have hsum:0≤∑ r∈T,if H r w then m else 0:=Finset.sum_nonneg (fun r _=>hR r)
  change (if P w then m else 0)≤(if Q w then m else 0)+∑ r∈T,if H r w then m else 0
  by_cases hp:P w
  · rw [ite_eq_left hp]
    rcases hcover w hp with hq|⟨r,hr,hh⟩
    · rw [ite_eq_left hq]
      linarith
    · have hsingle:(if H r w then m else 0)≤∑ r∈T,if H r w then m else 0 :=
        Finset.single_le_sum (f:=fun r=>if H r w then m else 0) (fun r _=>hR r) hr
      rw [ite_eq_left hh] at hsingle
      by_cases hq:Q w <;> simp [hq] <;> linarith
  · rw [ite_eq_right hp]
    have hq:0≤(if Q w then m else 0):=by split <;> simp [hm]
    exact add_nonneg hq hsum

/-- Iterating the actual two-to-one inequality while erasing a finite
set of coordinates. -/
theorem erase_mass_iterate {I:Type*} [DecidableEq I] (Z:Finset I → ℝ)
    (C T:Finset I) (hT:T⊆C)
    (hstep:∀ B⊆C,∀ p∈B,Z (B.erase p)≤2*Z B) :
    Z (C\T)≤(2:ℝ)^T.card*Z C := by
  induction T using Finset.induction_on generalizing C with
  | empty => simp
  | insert p T hp ih =>
    have hpC:p∈C:=hT (Finset.mem_insert_self _ _)
    have hTC:T⊆C.erase p:=by
      intro q hq
      refine Finset.mem_erase.mpr ⟨?_,hT (Finset.mem_insert_of_mem hq)⟩
      intro he
      exact hp (he ▸ hq)
    have he:C\insert p T=(C.erase p)\T:=by
      ext q
      simp only [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert]
      tauto
    rw [he,Finset.card_insert_of_notMem hp,pow_succ]
    calc
      _ ≤ (2:ℝ)^T.card*Z (C.erase p) :=
        ih _ hTC (fun B hB q hq=>hstep B (hB.trans (Finset.erase_subset _ _)) q hq)
      _ ≤ (2:ℝ)^T.card*(2*Z C) :=
        mul_le_mul_of_nonneg_left (hstep C (Finset.Subset.refl _) p hpC) (by positivity)
      _ = _ := by ring

/-- Actual finite good event: avoid precisely the retained patterns
whose remaining supports lie inside B. -/
def freeGood {I R:Type*} {A:I → Type*} [DecidableEq I]
    (T:Finset R) (E:R → Finset I) (v:R → ∀ i,A i) (B:Finset I)
    (z:∀ i,A i) : Prop :=
  ∀ r∈T,E r⊆B → ¬∀ q∈E r,z q=v r q

noncomputable def freeGoodMass {I R:Type*} [Fintype I] [DecidableEq I]
    {A:I → Type*} [∀ i,Fintype (A i)] (μ:∀ i,A i → ℝ)
    (T:Finset R) (E:R → Finset I) (v:R → ∀ i,A i) (B:Finset I) : ℝ :=
  finiteEventMass μ (freeGood T E v B)

/-- The exact one-coordinate recurrence, equivalent to
Z(B)≥L_p/2*Z(B\{p}) for uniform available alphabets. It is proved on
the normalized mass to avoid dividing by alphabet products. -/
theorem freeGoodMass_step {I R:Type*} [Fintype I] [DecidableEq I] [DecidableEq R]
    {A:I → Type*} [∀ i,Fintype (A i)] (μ:∀ i,A i → ℝ)
    (hm:∀ i x,0≤μ i x) (ht:∀ i,∑ x:A i,μ i x=1)
    (T:Finset R) (E:R → Finset I) (v:R → ∀ i,A i) (F:Finset I)
    (havoid:∀ p∈F,(∑ r∈T.filter (fun r=>p∈E r),∏ q∈E r,2*μ q (v r q))≤1)
    (B:Finset I) (hB:B⊆F) (p:I) (hp:p∈B) :
    freeGoodMass μ T E v (B.erase p)≤2*freeGoodMass μ T E v B := by
  let Z:=freeGoodMass μ T E v
  have hZ (B:Finset I):0≤Z B:=finiteEventMass_nonneg μ hm _
  change Z (B.erase p)≤2*Z B
  induction B using Finset.strongInductionOn generalizing p with
  | _ B ih =>
    let C:=B.erase p
    let V:=T.filter (fun r=>E r⊆B ∧ p∈E r)
    let H:=fun (r:R) (z:∀ i,A i)=>(∀ q∈E r,z q=v r q) ∧ freeGood T E v (B\E r) z
    have hcover:∀ z,freeGood T E v C z →
        freeGood T E v B z ∨ ∃ r∈V,H r z := by
      intro z hz
      by_cases hgood:freeGood T E v B z
      · exact Or.inl hgood
      · right
        have hex:∃ r∈T,E r⊆B ∧ ∀ q∈E r,z q=v r q := by
          by_contra hn
          apply hgood
          intro r hr he hh
          exact hn ⟨r,hr,he,hh⟩
        obtain ⟨r,hr,he,hh⟩:=hex
        have hpE:p∈E r:=by
          by_contra hn
          apply hz r hr _ hh
          intro q hq
          exact Finset.mem_erase.mpr ⟨fun h=>hn (h ▸ hq),he hq⟩
        refine ⟨r,Finset.mem_filter.mpr ⟨hr,he,hpE⟩,hh,?_⟩
        intro s hs hsub
        apply hz s hs
        intro q hq
        have hq':=Finset.mem_sdiff.mp (hsub hq)
        exact Finset.mem_erase.mpr ⟨fun h=>hq'.2 (h ▸ hpE),hq'.1⟩
    have hbad: Z C≤Z B+∑ r∈V,finiteEventMass μ (H r) :=
      finiteEventMass_cover μ hm _ _ _ _ hcover
    have hrow (r:R) (hr:r∈V):
        finiteEventMass μ (H r)≤(∏ q∈E r,2*μ q (v r q))*Z C/2 := by
      have he:=(Finset.mem_filter.mp hr).2
      have hsub:(E r).erase p⊆C:=by
        intro q hq
        have hh:=Finset.mem_erase.mp hq
        exact Finset.mem_erase.mpr ⟨hh.1,he.1 hh.2⟩
      have hcsub:C⊂B:=Finset.erase_ssubset hp
      have hstep:∀ B'⊆C,∀ q∈B',Z (B'.erase q)≤2*Z B' := by
        intro B' hB' q hq
        exact ih B' (lt_of_le_of_lt hB' hcsub) (hB'.trans ((Finset.erase_subset _ _).trans hB)) q hq
      have hi:=erase_mass_iterate Z C ((E r).erase p) hsub hstep
      have hdiff:C\(E r).erase p=B\E r:=by
        ext q
        simp only [C,Finset.mem_sdiff,Finset.mem_erase]
        constructor
        · intro h
          exact ⟨h.1.2,fun hq=>h.2 ⟨h.1.1,hq⟩⟩
        · intro h
          exact ⟨⟨fun e=>h.2 (e ▸ he.2),h.1⟩,fun hq=>h.2 hq.2⟩
      rw [hdiff] at hi
      have hnot:∀ z z', (∀ q∉E r,z q=z' q) →
          (freeGood T E v (B\E r) z↔freeGood T E v (B\E r) z') := by
        intro z z' hz
        constructor
        · intro h s hs hsub hh
          apply h s hs hsub
          intro q hq
          exact (hz q (Finset.mem_sdiff.mp (hsub hq)).2).trans (hh q hq)
        · intro h s hs hsub hh
          apply h s hs hsub
          intro q hq
          exact (hz q (Finset.mem_sdiff.mp (hsub hq)).2).symm.trans (hh q hq)
      have hprod:0≤∏ q∈E r,μ q (v r q):=Finset.prod_nonneg (fun q _=>hm _ _)
      have hmass:finiteEventMass μ (H r)=
          (∏ q∈E r,μ q (v r q))*Z (B\E r) :=
        finite_cylinder_independent μ ht (E r) (v r) _ hnot
      have hcard:((E r).erase p).card+1=(E r).card:=Finset.card_erase_add_one he.2
      have hcoef:∏ q∈E r,2*μ q (v r q)=
          (2:ℝ)^((E r).erase p).card*2*(∏ q∈E r,μ q (v r q)) := by
        rw [Finset.prod_mul_distrib,Finset.prod_const,←hcard,pow_succ]
      rw [hmass,hcoef]
      calc
        _ ≤ (∏ q∈E r,μ q (v r q))*((2:ℝ)^((E r).erase p).card*Z C) :=
          mul_le_mul_of_nonneg_left hi hprod
        _ = _ := by ring
    have hV:V⊆T.filter (fun r=>p∈E r):=by
      intro r hr
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1,(Finset.mem_filter.mp hr).2.2⟩
    have hsum:∑ r∈V,∏ q∈E r,2*μ q (v r q)≤1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hV (fun r _ _=>
        Finset.prod_nonneg (fun q _=>mul_nonneg (by norm_num) (hm _ _)))).trans
        (havoid p (hB hp))
    have hspoiled:∑ r∈V,finiteEventMass μ (H r)≤Z C/2:=by
      calc
        _ ≤ ∑ r∈V,(∏ q∈E r,2*μ q (v r q))*Z C/2 := Finset.sum_le_sum hrow
        _ = (∑ r∈V,∏ q∈E r,2*μ q (v r q))*Z C/2 := by
          simp only [div_eq_mul_inv,←Finset.sum_mul]
        _ ≤ Z C/2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          simpa using mul_le_mul_of_nonneg_right hsum (hZ C)
    linarith

end Erdos1189
