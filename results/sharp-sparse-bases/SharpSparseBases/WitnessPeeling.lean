module
public import SharpSparseBases.WitnessPrivateDraw
import all SharpSparseBases.WitnessGreedy
import all SharpSparseBases.WitnessProbability

/-! # Finite connected-component peeling of the actual test variables -/
@[expose] public section
namespace SharpSparseBases
universe u v w
variable {I : Type u} {α : I → Type v} {T : Type w}
variable [DecidableEq I] [DecidableEq T]

/-- The private-variable condition and the exact test dependency condition. -/
def PrivateSlot (slot : T→Finset I) (S : Finset T) (t : T) (i : I) : Prop :=
  i∈slot t ∧ ∀ t'∈S, i∉slot t'

def SlotConnected (slot : T→Finset I) (S : Finset T) : Prop :=
  ∀ A ⊆ S, A.Nonempty → (S\A).Nonempty →
    ∃ t∈A, ∃ q∈S\A, (slot t ∩ slot q).Nonempty

def SlotDegreeTwo (slot : T→Finset I) (S : Finset T) : Prop :=
  ∀ x∈S, ∀ y∈S, ∀ z∈S, x≠y → x≠z → y≠z → ¬∃ i, i∈slot x ∧ i∈slot y ∧ i∈slot z

/-- A finite order of actual removals, every removed test having a genuinely
private slot in the remaining set. -/
inductive SlotPeels (slot : T→Finset I) : Finset T→Prop
  | empty : SlotPeels slot ∅
  | insert {S : Finset T} {t : T} {i : I} :
      t∉S → PrivateSlot slot S t i → SlotPeels slot S → SlotPeels slot (insert t S)

/-- In a connected component with a nonempty set already deleted, peel every
remaining test. A slot shared with a deleted neighbor is private because every
variable occurs at most twice. -/
theorem slotPeels_after_delete (slot : T→Finset I) (C : Finset T)
    (hConn : SlotConnected slot C) (hDegree : SlotDegreeTwo slot C)
    (S : Finset T) (hS : S⊆C) (hdel : (C\S).Nonempty) :
    SlotPeels slot S := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases hE : S=∅
  · rw [hE]; exact SlotPeels.empty
  have hnon := Finset.ne_empty_iff_nonempty.mp hE
  obtain ⟨t,ht,q,hq,i,hi⟩ := hConn S hS hnon hdel
  have hi' := Finset.mem_inter.mp hi
  have hq' := Finset.mem_sdiff.mp hq
  let R := S.erase t
  have hR : R ⊂ S := Finset.erase_ssubset ht
  have hp : PrivateSlot slot R t i := by
    refine ⟨hi'.1,?_⟩
    intro t' ht' hi''
    have htR := Finset.mem_erase.mp ht'
    have htq : t≠q := fun h => hq'.2 (h ▸ ht)
    have hqt' : q≠t' := fun h => hq'.2 (h.symm ▸ htR.2)
    exact hDegree t (hS ht) q hq'.1 t' (hS htR.2) htq htR.1.symm hqt' ⟨i,hi'.1,hi'.2,hi''⟩
  have hdel' : (C\R).Nonempty := by
    exact ⟨q, Finset.mem_sdiff.mpr ⟨hq'.1, fun h => hq'.2 (Finset.erase_subset _ _ h)⟩⟩
  have hpeel := ih R hR ((Finset.erase_subset _ _).trans hS) hdel'
  have hnot : t∉R := Finset.notMem_erase _ _
  have h := SlotPeels.insert hnot hp hpeel
  rw [Finset.insert_erase ht] at h
  exact h

/-- A connected component starting with an initial private draw peels in full. -/
theorem slotPeels_of_private (slot : T→Finset I) (C : Finset T)
    (hConn : SlotConnected slot C) (hDegree : SlotDegreeTwo slot C)
    (t : T) (ht : t∈C) (i : I) (hp : PrivateSlot slot (C.erase t) t i) :
    SlotPeels slot C := by
  have hdel : (C\C.erase t).Nonempty := ⟨t,Finset.mem_sdiff.mpr ⟨ht,Finset.notMem_erase _ _⟩⟩
  have hh := slotPeels_after_delete slot C hConn hDegree (C.erase t) (Finset.erase_subset _ _) hdel
  have h := SlotPeels.insert (Finset.notMem_erase t C) hp hh
  rwa [Finset.insert_erase ht] at h

/-- Every test depends only on its specified variables. -/
def TestDepends (slot : T→Finset I) (test : T→(∀ i,α i)→Prop) : Prop :=
  ∀ t x y, (∀ i∈slot t, x i = y i) → (test t x ↔ test t y)

/-- Fixing all other variables leaves at most one satisfying value for a variable
used by the test. This is the precise separate-injectivity property. -/
def TestInjective (slot : T→Finset I) (test : T→(∀ i,α i)→Prop) : Prop :=
  ∀ t i, i∈slot t → ∀ x y, (∀ j,j≠i→x j=y j) → test t x → test t y → x i = y i

theorem peeled_success_bound [Fintype I] [∀ i,Fintype (α i)] [∀ i,Nonempty (α i)]
    (slot : T→Finset I) (test : T→(∀ i,α i)→Prop)
    (hdep : TestDepends slot test) (hinj : TestInjective slot test)
    (p : ℝ) (hp : 0≤p) (hsize : ∀ i,1/(Fintype.card (α i):ℝ)≤p)
    (S : Finset T) (hS : SlotPeels slot S) :
    uniformProb (fun x => ∀ t∈S,test t x) ≤ p^S.card := by
  classical
  induction hS with
  | empty =>
    have h : (fun x : ∀ i,α i => ∀ t∈(∅ : Finset T),test t x) = fun _=>True := by
      funext x; simp
    rw [h,Finset.card_empty,pow_zero]
    unfold uniformProb
    simp [uniformMean_const]
  | @insert S t i hnot hpriv hrest ih =>
    have he : (fun x : ∀ i,α i => ∀ q∈insert t S,test q x) =
        (fun x => test t x ∧ ∀ q∈S,test q x) := by
      funext x; simp
    rw [he,Finset.card_insert_of_notMem hnot,pow_succ]
    have hQ (x y : ∀ i,α i) (hxy : ∀ j,j≠i→x j=y j) :
        (∀ t∈S,test t x) ↔ (∀ t∈S,test t y) := by
      constructor <;> intro h q hq
      · exact (hdep q x y (fun j hj => hxy j (fun he => hpriv.2 q hq (he ▸ hj)))).mp (h q hq)
      · exact (hdep q x y (fun j hj => hxy j (fun he => hpriv.2 q hq (he ▸ hj)))).mpr (h q hq)
    have hh := privateDraw_integrate i (test t) (fun x => ∀ q∈S,test q x) hQ (hinj t i hpriv.1)
    have hN : 0≤1/(Fintype.card (α i):ℝ) := by positivity
    calc
      _ ≤ (1/(Fintype.card (α i):ℝ))*uniformProb (fun x => ∀ q∈S,test q x) := hh
      _ ≤ p*p^S.card := mul_le_mul (hsize i) ih (by unfold uniformProb uniformMean; positivity) hp
      _ = _ := by ring

/-- Closed components: drop one test and then peel the remaining component. -/
theorem closed_success_bound [Fintype I] [∀ i,Fintype (α i)] [∀ i,Nonempty (α i)]
    (slot : T→Finset I) (test : T→(∀ i,α i)→Prop)
    (hdep : TestDepends slot test) (hinj : TestInjective slot test)
    (p : ℝ) (hp : 0≤p) (hsize : ∀ i,1/(Fintype.card (α i):ℝ)≤p)
    (C : Finset T) (hConn : SlotConnected slot C) (hDegree : SlotDegreeTwo slot C)
    (t : T) (ht : t∈C) :
    uniformProb (fun x => ∀ q∈C,test q x) ≤ p^(C.card-1) := by
  classical
  have hdel : (C\C.erase t).Nonempty := ⟨t,Finset.mem_sdiff.mpr ⟨ht,Finset.notMem_erase _ _⟩⟩
  have hpeel := slotPeels_after_delete slot C hConn hDegree (C.erase t) (Finset.erase_subset _ _) hdel
  have hh := peeled_success_bound slot test hdep hinj p hp hsize (C.erase t) hpeel
  rw [Finset.card_erase_of_mem ht] at hh
  exact (uniformProb_mono (fun x hx q hq => hx q (Finset.erase_subset _ _ hq))).trans hh

end SharpSparseBases
