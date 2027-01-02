module
public import Erdos1189.PhysicalCoreDigits
public import Mathlib.Data.Fintype.EquivFin
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- Distinct multipliers can be selected independently within each
actual support fiber. Different fibers may reuse auxiliary
multipliers, exactly as in the manuscript. -/
theorem assign_core_multipliers {ι ρ:Type*} [DecidableEq ι]
    [Fintype ρ] [DecidableEq ρ]
    (s:ρ→Finset ι) (allowed:Finset ι→Finset ℕ)
    (hCard:∀ U,Fintype.card {r:ρ // s r=U}≤(allowed U).card) :
    ∃ d:ρ→ℕ,(∀ r,d r∈allowed (s r)) ∧
      ∀ a b,s a=s b→d a=d b→a=b := by
  classical
  have h (U:Finset ι) : Nonempty ({r:ρ // s r=U}↪↥(allowed U)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hCard U)
  let E (U:Finset ι):{r:ρ // s r=U}↪↥(allowed U):=Classical.choice (h U)
  let d (r:ρ):ℕ:=(E (s r) ⟨r,rfl⟩).val
  refine ⟨d,fun r=>(E (s r) ⟨r,rfl⟩).property,?_⟩
  intro a b hs hd
  have hh : (E (s a) ⟨a,rfl⟩).val=(E (s a) ⟨b,hs.symm⟩).val:=by
    have haux (U:Finset ι) (hU:s b=U) :
        (E U ⟨b,hU⟩).val=d b:=by subst U;rfl
    rw [haux]
    exact hd
  exact congrArg Subtype.val ((E (s a)).injective (Subtype.ext hh))

/-- Actual terminal moduli are injective in their original row
labels. The core prime set recovers the original support, and
the multiplier recovers the row within that support. -/
def terminalModulusEmbedding {ι ρ:Type*} [DecidableEq ι]
    (p:ι→ℕ) (hp:Function.Injective p) (hPrime:∀ i,(p i).Prime)
    (s:ρ→Finset ι) (d:ρ→ℕ) (C S:Finset ℕ)
    (hC:∀ i,p i∈C) (hSC:Disjoint S C)
    (hd:∀ r,0<d r) (hD:∀ r,(d r).primeFactors⊆S)
    (hUnique:∀ a b,s a=s b→d a=d b→a=b) :
    ρ↪ℕ where
  toFun r:=(∏ i∈s r,p i)*d r
  inj' a b he:=by
    let P:=(s a).image p
    let Q:=(s b).image p
    have hprodA:(∏ q∈P,q)=(∏ i∈s a,p i):=
      Finset.prod_image (fun i _ j _ h=>hp h)
    have hprodB:(∏ q∈Q,q)=(∏ i∈s b,p i):=
      Finset.prod_image (fun i _ j _ h=>hp h)
    have hPA:∀ q∈P,q.Prime:=by
      intro q hq
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hq
      exact hPrime i
    have hPB:∀ q∈Q,q.Prime:=by
      intro q hq
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hq
      exact hPrime i
    have hPC:P⊆C:=by
      intro q hq
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hq
      exact hC i
    have hQC:Q⊆C:=by
      intro q hq
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hq
      exact hC i
    have hda:Disjoint (d a).primeFactors C:=Finset.disjoint_left.mpr
      (fun q hq hqC=>Finset.disjoint_left.mp hSC (hD a hq) hqC)
    have hdb:Disjoint (d b).primeFactors C:=Finset.disjoint_left.mpr
      (fun q hq hqC=>Finset.disjoint_left.mp hSC (hD b hq) hqC)
    have he':(∏ q∈P,q)*d a=(∏ q∈Q,q)*d b:=by rw [hprodA,hprodB];exact he
    have hI:=core_modulus_identity C P Q (d a) (d b) (hd a) (hd b)
      hPA hPB hPC hQC hda hdb he'
    exact hUnique a b (Finset.image_injective hp hI.1) hI.2

/-- The physical terminal moduli have the exact same irreducibility
property as the original control table, under every reassignment,
after deleting the auxiliary digits from each row. -/
theorem terminal_modulus_irreducible {ι ρ:Type*} [DecidableEq ι] [DecidableEq ρ]
    (N:ℕ) (p:ι→ℕ) (hp:Function.Injective p) (hN:∀ i,p i∈N.primeFactors)
    (s:ρ→Finset ι) (d:ρ→ℕ) (C S:Finset ℕ)
    (hC:∀ i,p i∈C) (hSC:Disjoint S C)
    (hd:∀ r,0<d r) (hD:∀ r,(d r).primeFactors⊆S)
    (hUnique:∀ a b,s a=s b→d a=d b→a=b)
    (R:Finset ρ) (hI:RowIrreducible p s R) :
    RowIrreducible (digitAlphabet N) (coreOnlySupport N S)
      (R.map (terminalModulusEmbedding p hp
        (fun i=>Nat.prime_of_mem_primeFactors (hN i)) s d C S hC hSC hd hD hUnique)) := by
  let f:=terminalModulusEmbedding p hp
    (fun i=>Nat.prime_of_mem_primeFactors (hN i)) s d C S hC hSC hd hD hUnique
  apply rowIrreducible_embedding (coreDigitEmbedding N p hp hN)
    (coreDigitEmbedding_alphabet N p hp hN) (digitAlphabet_ge_two N)
    f s (coreOnlySupport N S) R _ hI
  intro r _
  exact coreOnlySupport_exact N p hp hN S C hSC hC (s r) (d r) (hd r) (hD r) (f r) rfl

end Erdos1189
