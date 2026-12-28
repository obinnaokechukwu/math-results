module

public import DoubleCritical.RecognitionActual
public import DoubleCritical.GeneralProbabilityEnvelope
public import DoubleCritical.AppendixAConstants

/-! The actual event (10) on the same complete PhaseSamples, using literal
construction cardinalities and existing strict numeric certificates only. -/

@[expose] public section
namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.ExplicitGrowth DoubleCritical.ExplicitConstants

universe u
variable {E : Type u} [Fintype E]
variable {m d : ℕ}

/-- The three literal cardinal identities from the actual graph construction.
The number of blocks here is the total, not the number of plane copies. -/
theorem recognition_actual_card_identities (hd : 1 ≤ d) :
    Fintype.card (Vertices (Block E m) d) =
      Fintype.card (Block E m) * (3 * 3^(d-1)) ∧
    Fintype.card (BinName (3^(d-1))) = 9 * 3^(d-1) ∧
    Fintype.card (Phases (Block E m) d) =
      (6*d+3) * Fintype.card (Block E m) := by
  refine ⟨?_,?_,?_⟩
  · change Fintype.card (Block E m × TernaryWord d) = _
    rw [Fintype.card_prod,ternary_word_card hd]
  · change Fintype.card (Fin 9 × Fin (3^(d-1))) = _
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  · change Fintype.card (Block E m × TernaryLevel d) = _
    rw [Fintype.card_prod,phase_count_per_root,Nat.mul_comm]

variable [Field E] [DecidableEq E]
variable {q half h : ℕ}
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h)
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

/-- Exact (10) for the arbitrary-dimensional construction supplied by the
existing numerical certificate, without assuming avoidance or recognition. -/
theorem actual_bad_recognition_general (cert : GeneralNumericCertificate d h)
    (hD : Fintype.card E = DGeneral d) (hm : m = MGeneral d) :
    16*(badSets hc hroom A hd G hclique 1).card≤Fintype.card (PhaseSamples A) := by
  have hK : Fintype.card (Block E m) = mGeneral d := by
    rw [block_card (E:=E) m,hD,hm]
    unfold mGeneral
    ac_rfl
  obtain ⟨hV0,hB0,hP0⟩ := recognition_actual_card_identities (E:=E) (m:=m) hd
  have hV : Fintype.card (Vertices (Block E m) d) = nGeneral d := by
    rw [hV0,hK]
    unfold nGeneral pGeneral
    ac_rfl
  have hB : Fintype.card (BinName (3^(d-1))) = sGeneral d := hB0
  have hP : Fintype.card (Phases (Block E m) d) = PGeneral d :=
    hP0.trans (congrArg (fun k : ℕ => (6*d+3)*k) hK)
  apply actual_bad_recognition_small A hc hroom hd G hclique
  rw [hV,hB,hP,hK]
  exact cert.recognitionBound.le

/-- Exact concrete Appendix A choice d=96 and original plane/copy counts. -/
theorem actual_bad_recognition_small96
    (hD : Fintype.card E = D96) (hm : m = M96) (hd96 : d = 96) :
    16*(badSets hc hroom A hd G hclique 1).card≤Fintype.card (PhaseSamples A) := by
  have hK : Fintype.card (Block E m) = m96 := by
    rw [block_card (E:=E) m,hD,hm]
    unfold m96
    ac_rfl
  have hp : 3^(d-1) = p96 := congrArg (fun j : ℕ => 3^(j-1)) hd96
  have hf : 6*d+3 = f96 := congrArg (fun j : ℕ => 6*j+3) hd96
  obtain ⟨hV0,hB0,hP0⟩ := recognition_actual_card_identities (E:=E) (m:=m) hd
  have hV : Fintype.card (Vertices (Block E m) d) = n96 := by
    rw [hV0,hK,hp]
    unfold n96
    ac_rfl
  have hB : Fintype.card (BinName (3^(d-1))) = s96 :=
    hB0.trans (congrArg (fun p : ℕ => 9*p) hp)
  have hP : Fintype.card (Phases (Block E m) d) = P96 :=
    hP0.trans (congrArg₂ (fun f k : ℕ => f*k) hf hK)
  apply actual_bad_recognition_small A hc hroom hd G hclique
  rw [hV,hB,hP,hK,hp]
  exact appendixA_bound10_num.le

end DoubleCritical.SpecialForms
