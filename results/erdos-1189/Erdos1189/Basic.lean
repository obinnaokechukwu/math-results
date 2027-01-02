module
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- A finite set of distinct integer moduli greater than one.
The Finset representation enforces distinctness. -/
def ValidModuli (S:Finset ℕ) : Prop := ∀ n∈S,2≤n

/-- The literal covering of all integers by one residue per modulus. -/
def Covers (S:Finset ℕ) (a:ℕ→ℤ) : Prop :=
  ∀ z:ℤ,∃ n∈S,(n:ℤ)∣z-a n

/-- A set is coverable if some assignment of residues covers all integers. -/
def Coverable (S:Finset ℕ) : Prop :=
  ValidModuli S ∧ ∃ a:ℕ→ℤ,Covers S a

/-- Irreducibility rules out every covering assignment on every proper
subset, not only restrictions of the currently displayed assignment. -/
def Irreducible (S:Finset ℕ) : Prop :=
  Coverable S ∧ ∀ T:Finset ℕ,T⊂S→¬Coverable T

theorem validModuli_subset {S T:Finset ℕ} (h:T⊆S) (hS:ValidModuli S) : ValidModuli T :=
  fun n hn=>hS n (h hn)

theorem covers_mono {S T:Finset ℕ} {a:ℕ→ℤ} (h:S⊆T) (hS:Covers S a) : Covers T a := by
  intro z
  obtain ⟨n,hn,hz⟩:=hS z
  exact ⟨n,h hn,hz⟩

theorem coverable_mono {S T:Finset ℕ} (h:S⊆T) (hT:ValidModuli T) (hS:Coverable S) :
    Coverable T := by
  obtain ⟨a,ha⟩:=hS.2
  exact ⟨hT,a,covers_mono h ha⟩

theorem coverable_nonempty {S:Finset ℕ} (hS:Coverable S) : S.Nonempty := by
  obtain ⟨a,ha⟩:=hS.2
  obtain ⟨n,hn,_⟩:=ha 0
  exact ⟨n,hn⟩

/-- It suffices to forbid every single deletion, provided that each
deletion is allowed a completely new assignment. -/
theorem irreducible_iff_erase (S:Finset ℕ) :
    Irreducible S ↔ Coverable S ∧ ∀ n∈S,¬Coverable (S.erase n) := by
  constructor
  · intro h
    exact ⟨h.1,fun n hn=>h.2 _ (Finset.erase_ssubset hn)⟩
  · rintro ⟨hS,hErase⟩
    refine ⟨hS,?_⟩
    intro T ht hT
    obtain ⟨n,hn,hsub⟩:=Finset.ssubset_iff_exists_subset_erase.mp ht
    exact hErase n hn (coverable_mono hsub (validModuli_subset (Finset.erase_subset _ _) hS.1) hT)

/-- Every finite covering set has an irreducible subset, without assuming
the first assignment remains valid after any deletion. -/
theorem exists_irreducible_subset (S:Finset ℕ) (hS:Coverable S) :
    ∃ T:Finset ℕ,T⊆S ∧ Irreducible T := by
  classical
  refine S.strongInductionOn (p:=fun U=>Coverable U→∃ T:Finset ℕ,T⊆U∧Irreducible T) ?_ hS
  intro U ih hU
  by_cases h:∃ T:Finset ℕ,T⊂U∧Coverable T
  · obtain ⟨T,ht,hT⟩:=h
    obtain ⟨V,hV,hI⟩:=ih T ht hT
    exact ⟨V,hV.trans (Finset.ssubset_iff_subset_ne.mp ht).1,hI⟩
  · exact ⟨U,Finset.Subset.rfl,⟨hU,fun T ht hT=>h ⟨T,ht,hT⟩⟩⟩

/-- A proper subset necessarily leaves an integer uncovered under any
newly chosen assignment of residues. -/
theorem irreducible_subset_escape {S T:Finset ℕ} (hS:Irreducible S) (ht:T⊂S) (a:ℕ→ℤ) :
    ∃ z:ℤ,∀ n∈T,¬(n:ℤ)∣z-a n := by
  classical
  have hv:=validModuli_subset (Finset.ssubset_iff_subset_ne.mp ht).1 hS.1.1
  by_contra h
  apply hS.2 T ht
  refine ⟨hv,a,?_⟩
  intro z
  by_contra hn
  exact h ⟨z,fun n hnt hz=>hn ⟨n,hnt,hz⟩⟩

/-- The common period is the genuine finite least common multiple. -/
def commonPeriod (S:Finset ℕ) : ℕ := S.lcm id

theorem modulus_dvd_period {S:Finset ℕ} {n:ℕ} (hn:n∈S) : n∣commonPeriod S :=
  Finset.dvd_lcm (f:=id) hn

theorem period_dvd {S:Finset ℕ} {N:ℕ} (h:∀ n∈S,n∣N) : commonPeriod S∣N :=
  Finset.lcm_dvd h

theorem period_pos {S:Finset ℕ} (hS:ValidModuli S) : 0<commonPeriod S := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr (fun n hn=>by change n≠0; have h:=hS n hn; omega)

theorem modulus_hit_periodic {n N:ℕ} (hn:n∣N) (a z k:ℤ) :
    (n:ℤ)∣z+k*(N:ℤ)-a ↔ (n:ℤ)∣z-a := by
  have hd:(n:ℤ)∣(N:ℤ):=Int.natCast_dvd_natCast.mpr hn
  have hmul:(n:ℤ)∣k*(N:ℤ):=dvd_mul_of_dvd_right hd _
  rw [show z+k*(N:ℤ)-a=(z-a)+k*(N:ℤ) by omega]
  exact dvd_add_left hmul

/-- An assignment covers all integers precisely when it covers the
complete residue interval for any positive common multiple. -/
theorem covers_iff_period {S:Finset ℕ} (a:ℕ→ℤ) {N:ℕ} (hN:0<N)
    (hd:∀ n∈S,n∣N) :
    Covers S a ↔ ∀ r : ℤ, 0 ≤ r → r < (N:ℤ) → ∃ n∈S,(n:ℤ)∣r-a n := by
  constructor
  · intro h r _ _
    exact h r
  · intro h z
    have hN':0<(N:ℤ):=Int.natCast_pos.mpr hN
    obtain ⟨n,hn,hHit⟩:=h (z%(N:ℤ)) (Int.emod_nonneg _ (ne_of_gt hN')) (Int.emod_lt_of_pos _ hN')
    refine ⟨n,hn,?_⟩
    have hp: (n:ℤ)∣(z%(N:ℤ))+z/(N:ℤ)*(N:ℤ)-a n :=
      (modulus_hit_periodic (hd n hn) (a n) (z%(N:ℤ)) (z/(N:ℤ))).mpr hHit
    rw [Int.emod_add_ediv_mul] at hp
    exact hp

theorem covers_iff_commonPeriod {S:Finset ℕ} (hS:ValidModuli S) (a:ℕ→ℤ) :
    Covers S a ↔ ∀ r : ℤ, 0 ≤ r → r < (commonPeriod S:ℤ) → ∃ n∈S,(n:ℤ)∣r-a n :=
  covers_iff_period a (period_pos hS) (fun _ hn=>modulus_dvd_period hn)

end Erdos1189
