module

public import DoubleCritical.SpecialPhaseData
public import DoubleCritical.RequestTransversals

/-! # Exact separator certificate adapter, split from SpecialPhaseData. -/

@[expose] public section

namespace DoubleCritical.SpecialForms

universe u v
variable {B : Type u} [Fintype B] [DecidableEq B]
variable {N : Type v} [Fintype N] [DecidableEq N]
variable {d : ℕ} {b₀ : B} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))} {h : ℕ}
variable (A : SpecialSetCertificate b₀ M C h)

namespace SpecialSetCertificate

variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

variable (Q : BinPacking A N)

omit [DecidableEq N] in
theorem toSeparators (hd : 4≤d) (hmin : 1≤h) (hpos : h<3^(d-1))
    {s q : ℕ} (H : (A.toPhaseData G hclique Q).Conditions (3^(d-1)) s q h) :
    (A.toPhaseData G hclique Q).Separators H where
  hpos := hmin
  specialTwice := A.special_twice hd
  separateTwice := fun _ _ hne=>A.separate_twice hd hne
  overlap := fun _ _ hne=>A.special_sparse hpos hne

end SpecialSetCertificate

end DoubleCritical.SpecialForms
