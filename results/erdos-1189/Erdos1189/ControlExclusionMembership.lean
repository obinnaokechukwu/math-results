module
public import Erdos1189.CodeRestriction
public import Erdos1189.SwitchActivation

@[expose] public section
namespace Erdos1189

/-- Retained applicable row's assigned symbol belongs to the genuine
switch exclusion set. Captures the same filter decidability as its
definition, before any classical finite-roster caller. -/
theorem switchExcluded_mem_of_matches {R:Type*} [DecidableEq R] {S T:ℕ}
    (A B:Finset R) (a:R → Fin S) (b:R → Fin T) (z:Fin S) (x:Fin T)
    (r:R) (hr:r∈A∩B) (ha:a r=z) (hb:b r=x) :
    x∈switchExcluded A B a b z :=
  Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨hr,ha⟩,hb⟩

/-- Applicable row in the given actual code block excludes its assigned
prime symbol, with the exact same finite filter as its definition. -/
theorem codeExcluded_mem_of_matches {R:Type*} [DecidableEq R] {h P:ℕ}
    {m:Fin h → ℕ} (A:Finset R) (B:Fin h → Finset R)
    (a:R → ∀ i,Fin (m i)) (b:R → Fin P) (z:∀ i,Fin (m i))
    (i:Fin h) (x:Fin P) (r:R) (hr:r∈A∩B i) (ha:a r i=z i) (hb:b r=x) :
    x∈codeExcluded A B a b z :=
  Finset.mem_image.mpr ⟨r,Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hr,ha⟩⟩,hb⟩

end Erdos1189
