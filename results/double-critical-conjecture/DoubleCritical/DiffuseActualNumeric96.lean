module

public import DoubleCritical.DiffuseActualNumeric
public import DoubleCritical.AppendixAConstants

/-! The exact Appendix A bound (11) for the same concrete event 2.
The block, vertex, and phase counts follow from the actual construction;
no event-smallness or independent auxiliary experiment is assumed. -/

@[expose] public section
namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.ExplicitConstants

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (hc : Fintype.card E = 2 * half) (hroom : (6*d+3)*3*q ≤ half)
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1 ≤ d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C, ∀ x∈S, ∀ y∈S, x≠y → G.Adj x y)

theorem actual_bad_diffuse_small96
    (hD : Fintype.card E = D96) (hm : m = M96) (hd96 : d = 96) :
    16 * (badSets hc hroom A hd G hclique 2).card ≤
      Fintype.card (PhaseSamples A) := by
  have hblocks : Fintype.card (Block E m) = m96 := by
    rw [block_card (E := E) m, hD, hm]
    unfold m96
    ac_rfl
  have hp : 3^(d-1) = p96 := congrArg (fun j : ℕ => 3^(j-1)) hd96
  have hf : 6*d+3 = f96 := congrArg (fun j : ℕ => 6*j+3) hd96
  obtain ⟨hV0,_,hP0⟩ := recognition_actual_card_identities (E:=E) (m:=m) hd
  have hV : Fintype.card (Vertices (Block E m) d) = n96 := by
    rw [hV0,hblocks,hp]
    unfold n96
    ac_rfl
  have hP : Fintype.card (Phases (Block E m) d) = P96 :=
    hP0.trans (congrArg₂ (fun f k : ℕ => f*k) hf hblocks)
  have hN : 0 < Fintype.card (Vertices (Block E m) d) :=
    Fintype.card_pos_iff.mpr ⟨(b₀,fun _ => 0)⟩
  have hnum : 200*Fintype.card (Phases (Block E m) d) ≤ 2*3^(d-1) := by
    apply diffuse_base_le (Fintype.card (Vertices (Block E m) d))
      (200*Fintype.card (Phases (Block E m) d)) (2*3^(d-1)) hN
    rw [hV,hP,hp]
    exact appendixA_bound11_num
  have hV' : Fintype.card (DV (E:=E) (m:=m) (d:=d)) = n96 := hV
  have hP' : Fintype.card (DP (E:=E) (m:=m) (d:=d)) = P96 := hP
  have hr := actual_bad_diffuse200_raw A hc hroom hd G hclique hnum
  apply diffuse_count_small (badSets hc hroom A hd G hclique 2).card
    (Fintype.card (PhaseSamples A)) (Fintype.card (DV (E:=E) (m:=m) (d:=d)))
    (200*Fintype.card (DP (E:=E) (m:=m) (d:=d))) (2*3^(d-1))
    (Nat.mul_pos (by decide : 0 < (2:ℕ)) (Nat.pow_pos (n:=d-1) (by decide : 0 < (3:ℕ))))
  · exact hr
  · rw [hV',hP',hp]
    exact appendixA_bound11_num

end DoubleCritical.SpecialForms
