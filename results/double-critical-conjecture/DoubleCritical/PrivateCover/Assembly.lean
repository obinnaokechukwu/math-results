module

public import DoubleCritical.PrivateCover.FiberLabels
public import DoubleCritical.PrivateCover.DirectionSpan
public import DoubleCritical.PrivateCover.ReportingLift

/-!
# Assembly of the complete prescribed-private-output construction

Exact manuscript Lemma 3.1, given the actual binary field of size 2^j.
The field construction is discharged in the two distinct final wrappers:
the original Mathlib GaloisField route and the narrower genuine roots
subfield route. Every other obligation has a candidate proof in this
module family, no assumed cover/greedy theorem or abstract reporting map.
-/

@[expose] public section
namespace DoubleCritical.PrivateCover

variable {K U : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
  [FiniteDimensional (ZMod 2) K] [Fintype K] [Fintype U] [DecidableEq K]

/-- The entire finite reporting construction on the actual field. Its
hypotheses are exactly the field facts proved for odd j, not extra
geometrical or combinatorial assumptions. -/
theorem lemma31_from_field (j : ℕ) (hj : 3≤j)
    (hKdim : Module.finrank (ZMod 2) K=j)
    (hKcard : Fintype.card K=2^j)
    (hCube : Function.Bijective (fun x:K=>x^3))
    (hlo : 2^j/2≤Fintype.card U) (hhi : Fintype.card U≤2^j) :
    Lemma31Conclusion j U := by
  classical
  have hEven : 2∣2^j := dvd_pow (dvd_refl 2) (by omega)
  have hmod : 2^j%2=0 := Nat.dvd_iff_mod_eq_zero.mp hEven
  have hqpos : 0<2^j := pow_pos (by decide) _
  have hmq : Fintype.card U≤Fintype.card K := hKcard.symm ▸ hhi
  have hq : Fintype.card K≤2*Fintype.card U := by rw [hKcard];omega
  have hm : 0<Fintype.card U := by rw [hKcard] at hq; omega
  let g := groupFibers K U hm
  have hg : Function.Surjective g := groupFibers_surjective K U hm hmq
  have hfib := groupFibers_single_or_pair K U hm hmq hq
  let report := groupedCarrier hCube g
  have hsurj : Function.Surjective report := groupedCarrier_surjective hCube g hg
  have hdim : Module.finrank (ZMod 2) (K×K)=2*j := by
    rw [Module.finrank_prod,hKdim]
    omega
  obtain ⟨D,hDcard,hD⟩ := affine_blocking_set (V:=K×K) j hj hdim
  let I := DirectionIndex D
  let d := directionVector D
  have hspan : Submodule.span (ZMod 2) (Set.range d)=⊤ :=
    directions_span_top D hD
  have hgeo : GeometricReporting d report := by
    intro a b hab
    obtain ⟨C,hC,hA,hcov,hpriv⟩ := grouped_affine_private_cover hCube g hg hfib a b hab
    refine ⟨C,?_,hcov,hpriv⟩
    intro F hF
    obtain ⟨p,hp,_,_⟩ := hpriv F hF
    obtain ⟨W,hW,hEq⟩ := twoEquationRegion_coset (hA F hF) hp
    exact ⟨W,p,hEq,freeDirections_span_codim_two D hD W hW⟩
  let n := 2 * Fintype.card I
  have hnpos : 0<n := by
    by_contra h
    have h0 : Fintype.card I=0 := by unfold n at h;omega
    have he : IsEmpty I := Fintype.card_eq_zero_iff.mp h0
    have hrange : Set.range d=∅ := Set.range_eq_empty_iff.mpr he
    rw [hrange,Submodule.span_empty] at hspan
    exact bot_ne_top hspan
  have hnbound : n≤96*j := direction_index_bit_bound D j hDcard
  have hcard : Fintype.card (I×Bool)=n := by
    rw [Fintype.card_prod,Fintype.card_bool]
    exact Nat.mul_comm _ _
  let e : Fin n≃I×Bool := (Fintype.equivFinOfCardEq hcard).symm
  let ρ : TwinWord I→U := fun w=>report (doubleBitSum d w)
  have hρ : TwinReportingProperties ρ := twin_reporting_lift d report hspan hsurj hgeo
  exact ⟨n,hnpos,hnbound,(fun w=>ρ (unflattenWord e w)),
    reporting_relabel e ρ hρ⟩

end DoubleCritical.PrivateCover
