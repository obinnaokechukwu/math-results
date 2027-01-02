module
public import Erdos1189.RecurrenceEnumeration
public import Erdos1189.PrimeDigitModel
public import Erdos1189.RowRelabel
public import Erdos1189.MaxProduct
public import Erdos1189.IntegerSimpson
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

noncomputable def recurrenceModuli (V : Finset ℕ) : Finset (Finset ℕ) := by
  classical
  let N := commonPeriod V
  let p := digitAlphabet N
  let support : V→Finset (Digit N) := fun n=>modulusSupport N n.val
  let is : List (Digit N) := (Finset.univ : Finset (Digit N)).toList
  exact (enumerateIrreducible (p:=p) support is).image
    (fun R=>R.image (fun n : V=>n.val))

/-- This is the recurrence on the actual finite given moduli, not an
enumeration by fixed residue-system assignments or a definition by filtering
irreducibility itself. Every output admits a complete covering assignment. -/
theorem recurrenceModuli_spec (V : Finset ℕ) (hV : ValidModuli V) (S : Finset ℕ) :
    S∈recurrenceModuli V ↔ S⊆V ∧ Irreducible S := by
  classical
  let N := commonPeriod V
  let p := digitAlphabet N
  let support : V→Finset (Digit N) := fun n=>modulusSupport N n.val
  let is : List (Digit N) := (Finset.univ : Finset (Digit N)).toList
  have hp : ∀ i,2≤p i := digitAlphabet_ge_two N
  have hi : is.Nodup := Finset.nodup_toList _
  have hfull : ∀ i,i∈is := by intro i; simp [is]
  let E := primeDigitEncoding V N hV (period_pos hV) (fun n hn=>modulus_dvd_period hn)
  have hR (R : Finset V) :
      RowIrreducible p support R ↔ RowIrreducible p (modulusSupport N)
        (R.image (fun n : V => n.val)) :=
    rowIrreducible_relabel p p support (modulusSupport N) R Subtype.val id
      Function.surjective_id (fun _ _ _ _ h=>Subtype.ext h) (fun _ _ _ _=>Iff.rfl) hp
  have hSub (R : Finset V) : R.image (fun n : V=>n.val)⊆V := by
    intro n hn
    obtain ⟨r,_,he⟩:=Finset.mem_image.mp hn
    exact he ▸ r.property
  change S∈(enumerateIrreducible (p:=p) support is).image
      (fun R=>R.image (fun n : V=>n.val)) ↔ S⊆V ∧ Irreducible S
  rw [Finset.mem_image]
  constructor
  · rintro ⟨R,hR0,he⟩
    subst S
    refine ⟨hSub R,(E.irreducible_iff hV (hSub R)).mpr ?_⟩
    exact (hR R).mp ((enumerateIrreducible_spec (fun i=>by have := hp i; omega) support is hi hfull R).mp hR0)
  · rintro ⟨hs,hI⟩
    let R : Finset V := Finset.univ.filter fun n=>n.val∈S
    have hIm : R.image (fun n : V=>n.val)=S := by
      ext n
      constructor
      · intro hn
        obtain ⟨r,hr,he⟩:=Finset.mem_image.mp hn
        exact he ▸ (Finset.mem_filter.mp hr).2
      · intro hn
        exact Finset.mem_image.mpr ⟨⟨n,hs hn⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩,rfl⟩
    refine ⟨R,(enumerateIrreducible_spec (fun i=>by have := hp i; omega) support is hi hfull R).mpr ?_,hIm⟩
    apply (hR R).mpr
    rw [hIm]
    exact (E.irreducible_iff hV hs).mp hI

theorem recurrenceModuli_witness (V : Finset ℕ) (hV : ValidModuli V) (S : Finset ℕ)
    (hS : S∈recurrenceModuli V) : ∃ a : ℕ→ℤ,Covers S a :=
  ((recurrenceModuli_spec V hV S).mp hS).2.1.2

theorem costUniverse_valid (k : ℕ) : ValidModuli (costUniverse k) :=
  fun n hn=>(mem_costUniverse k n).mp hn |>.1

theorem irreducible_subset_costUniverse (S : Finset ℕ) (hI : Irreducible S) (k : ℕ)
    (hc : S.card=k) : S⊆costUniverse k := by
  intro n hn
  have hcost := irreducible_primePowerCost S hI
  have hn' : n≠0 := by have := hI.1.1 n hn; omega
  have hle := primePowerCost_mono_dvd (Nat.ne_of_gt (period_pos hI.1.1)) (modulus_dvd_period hn)
  exact (mem_costUniverse k n).mpr ⟨hI.1.1 n hn,by omega⟩

noncomputable def irreducibleRoster (k : ℕ) : Finset (Finset ℕ) :=
  (recurrenceModuli (costUniverse k)).filter fun S=>S.card=k

theorem irreducibleRoster_spec (k : ℕ) (S : Finset ℕ) :
    S∈irreducibleRoster k ↔ Irreducible S ∧ S.card=k := by
  rw [irreducibleRoster,Finset.mem_filter,recurrenceModuli_spec _ (costUniverse_valid k)]
  exact ⟨fun ⟨h,hc⟩=>⟨h.2,hc⟩,fun ⟨h,hc⟩=>⟨⟨irreducible_subset_costUniverse S h k hc,h⟩,hc⟩⟩

end Erdos1189
