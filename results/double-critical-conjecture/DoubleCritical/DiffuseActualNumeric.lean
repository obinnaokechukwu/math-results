module

public import DoubleCritical.DiffuseActual
public import DoubleCritical.GeneralProbabilityEnvelope
public import DoubleCritical.RecognitionActualNumeric

@[expose] public section
namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.ExplicitGrowth

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}

omit [Field E] [DecidableEq E] in
theorem diffuse_general_blocks
    (hD : Fintype.card E = DGeneral d) (hm : m = MGeneral d) :
    Fintype.card (Block E m) = mGeneral d := by
  calc
    Fintype.card (Block E m) = m * (2 * Fintype.card E ^ 2) :=
      block_card (E := E) m
    _ = MGeneral d * (2 * (DGeneral d)^2) := by rw [hD, hm]
    _ = mGeneral d := by unfold mGeneral; ac_rfl

omit [Field E] [DecidableEq E] in
theorem diffuse_general_vertices (hd : 1 ≤ d)
    (hD : Fintype.card E = DGeneral d) (hm : m = MGeneral d) :
    Fintype.card (Vertices (Block E m) d) = nGeneral d := by
  have hV := (recognition_actual_card_identities (E:=E) (m:=m) hd).1
  rw [hV, diffuse_general_blocks (E := E) (m := m) (d := d) hD hm]
  unfold nGeneral pGeneral
  ac_rfl

omit [Field E] [DecidableEq E] in
theorem diffuse_general_phases
    (hD : Fintype.card E = DGeneral d) (hm : m = MGeneral d) :
    Fintype.card (Phases (Block E m) d) = PGeneral d := by
  change Fintype.card (Block E m × TernaryLevel d) = PGeneral d
  rw [Fintype.card_prod,phase_count_per_root,
    diffuse_general_blocks (E:=E) (m:=m) (d:=d) hD hm]
  unfold PGeneral fGeneral
  ac_rfl

/-- Symbolic exponent transfer, so elaboration need not evaluate 640. -/
theorem diffuse_base_le_power (S U D k : ℕ) (hS : 1 ≤ S)
    (hcert : S*U^k < D^k) : U ≤ D := by
  by_contra hnot
  have hDU : D ≤ U := by omega
  have hp : D^k ≤ U^k := Nat.pow_le_pow_left hDU _
  have hU : U^k ≤ S*U^k := by
    calc
      U^k = 1*U^k := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hS
  exact (not_lt_of_ge (hp.trans hU)) hcert

/-- The strict existing certificate already implies the ratio base bound;
no avoidance or event smallness premise enters this derivation. -/
theorem diffuse_base_le (n U D : ℕ) (hn : 0 < n)
    (hcert : 16*n^200*U^640 < D^640) : U ≤ D :=
  diffuse_base_le_power (16*n^200) U D 640
    (Nat.mul_pos (by decide) (Nat.pow_pos hn)) hcert

/-- Abstract natural-number cancellation before substituting large powers. -/
theorem diffuse_count_small_arith (k N S U D : ℕ) (hD : 0 < D)
    (hraw : k*D ≤ N*S*U) (hcert : 16*S*U < D) : 16*k ≤ N := by
  apply Nat.le_of_mul_le_mul_right (c:=D) _ hD
  calc
    (16*k)*D = 16*(k*D) := Nat.mul_assoc _ _ _
    _ ≤ 16*(N*S*U) := Nat.mul_le_mul_left _ hraw
    _ = N*(16*S*U) := by ac_rfl
    _ ≤ N*D := Nat.mul_le_mul_left _ hcert.le

/-- Transfer the actual natural-number event count with strict numeric
certificate. This also covers zero bad-event cardinality. -/
theorem diffuse_count_small (k N n U D : ℕ) (hD : 0 < D)
    (hraw : k*D^640 ≤ N*n^200*U^640)
    (hcert : 16*n^200*U^640 < D^640) : 16*k ≤ N := by
  have hgeneric (e : ℕ) (hr : k*D^e ≤ N*n^200*U^e)
      (hc : 16*n^200*U^e < D^e) : 16*k ≤ N :=
    diffuse_count_small_arith k N (n^200) (U^e) (D^e)
      (Nat.pow_pos hD) hr hc
  exact hgeneric 640 hraw hcert

variable (hc : Fintype.card E = 2 * half) (hroom : (6*d+3)*3*q ≤ half)
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1 ≤ d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C, ∀ x∈S, ∀ y∈S, x≠y → G.Adj x y)

theorem actual_bad_diffuse_general
    (cert : GeneralNumericCertificate d h)
    (hD : Fintype.card E = DGeneral d) (hm : m = MGeneral d) :
    16 * (badSets hc hroom A hd G hclique 2).card ≤
      Fintype.card (PhaseSamples A) := by
  have hV := diffuse_general_vertices (E := E) (m := m) (d := d) hd hD hm
  have hP := diffuse_general_phases (E := E) (m := m) (d := d) hD hm
  have hN : 0 < Fintype.card (Vertices (Block E m) d) :=
    Fintype.card_pos_iff.mpr ⟨(b₀,fun _ => 0)⟩
  have hp : 3^(d-1) = pGeneral d := rfl
  have hnum : 200*Fintype.card (Phases (Block E m) d) ≤ 2*3^(d-1) := by
    apply diffuse_base_le (Fintype.card (Vertices (Block E m) d))
      (200*Fintype.card (Phases (Block E m) d)) (2*3^(d-1)) hN
    rw [hV,hP,hp]
    exact cert.diffuseBound
  have hV' : Fintype.card (DV (E:=E) (m:=m) (d:=d)) = nGeneral d := hV
  have hP' : Fintype.card (DP (E:=E) (m:=m) (d:=d)) = PGeneral d := hP
  have hr := actual_bad_diffuse200_raw A hc hroom hd G hclique hnum
  apply diffuse_count_small (badSets hc hroom A hd G hclique 2).card
    (Fintype.card (PhaseSamples A)) (Fintype.card (DV (E:=E) (m:=m) (d:=d)))
    (200*Fintype.card (DP (E:=E) (m:=m) (d:=d))) (2*3^(d-1))
    (Nat.mul_pos (by decide : 0 < (2:ℕ)) (Nat.pow_pos (n:=d-1) (by decide : 0 < (3:ℕ))))
  · exact hr
  · rw [hV',hP',hp]
    exact cert.diffuseBound

end DoubleCritical.SpecialForms
