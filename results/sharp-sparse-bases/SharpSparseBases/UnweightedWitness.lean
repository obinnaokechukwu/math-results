module
public import SharpSparseBases.Tables
public import SharpSparseBases.WitnessMatching
public import SharpSparseBases.WitnessProbability
import all SharpSparseBases.WitnessGreedy
import all SharpSparseBases.WitnessProbability

/-! # Actual unweighted samples and marked witnesses -/
@[expose] public section
namespace SharpSparseBases
universe u
variable {X A Last : Type u} {d b k : ℕ} {Z : Fin d → Type u}

abbrev UnweightedSample (Z : Fin d → Type u) (Last : Type u) (b : ℕ) :=
  (∀ i, Fin b → Z i) × (Fin b → Last)

abbrev UnweightedWitness (A : Type u) (d b k : ℕ) :=
  Σ S : {S : Finset A // S.card = k}, Fin (d+1) → ({a // a ∈ S.val} ↪ Fin b)

/-- A test uses only those actual drawn slots assigned to that symbol. -/
def witnessSuccess (T : SolvedTable X A Z Last) (x : X)
    (w : UnweightedWitness A d b k) (sample : UnweightedSample Z Last b) : Prop :=
  ∀ a : {a // a ∈ w.1.val},
    sample.2 (w.2 (Fin.last d) a) =
      T.F x a.val (fun i => sample.1 i (w.2 i.castSucc a))

/-- The actual covered symbols in a row of the sample, not just successful witnesses. -/
noncomputable def sampleRowCover [Fintype A] [Fintype (Tuple Z)] [DecidableEq A]
    (T : SolvedTable X A Z Last) (x : X) (sample : UnweightedSample Z Last b) : Finset A :=
  by classical exact Finset.univ.filter (fun a =>
    ∃ z : Tuple Z, (∀ i, z i ∈ Set.range (sample.1 i)) ∧ T.F x a z ∈ Set.range sample.2)

theorem witnessTarget_subset_sampleRowCover [Fintype A] [Fintype (Tuple Z)] [DecidableEq A]
    (T : SolvedTable X A Z Last) (x : X) (w : UnweightedWitness A d b k)
    (sample : UnweightedSample Z Last b) (hw : witnessSuccess T x w sample) :
    w.1.val ⊆ sampleRowCover T x sample := by
  classical
  intro a ha
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_,?_⟩
  · exact fun i => sample.1 i (w.2 i.castSucc ⟨a,ha⟩)
  · intro i
    exact ⟨w.2 i.castSucc ⟨a,ha⟩,rfl⟩
  · exact ⟨w.2 (Fin.last d) ⟨a,ha⟩, hw ⟨a,ha⟩⟩

/-- Exact slot assignment probability when the slots are given by an injection. -/
theorem injectedDraw_prob {I : Type u} [Fintype I] [Fintype Last] [Nonempty Last] [DecidableEq Last]
    (e : I ↪ Fin b) (v : I → Last) :
    uniformProb (fun (f : Fin b → Last) => ∀ i, f (e i) = v i) =
      1 / (Fintype.card Last : ℝ)^Fintype.card I := by
  classical
  let S := injectionSlots e
  have h (y : {y // y ∈ S}) : ∃ i, e i = y.val := by
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp y.property
    exact ⟨i,hi⟩
  let newV (y : {y // y ∈ S}) : Last := v (Classical.choose (h y))
  have he (f : Fin b → Last) :
      (∀ i, f (e i) = v i) ↔ (∀ y : {y // y ∈ S}, f y.val = newV y) := by
    constructor
    · intro hf y
      rw [← Classical.choose_spec (h y)]
      exact hf _
    · intro hf i
      let y : {y // y ∈ S} := ⟨e i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
      have hi : Classical.choose (h y) = i := e.injective (Classical.choose_spec (h y))
      simpa only [newV,hi] using hf y
  have hP : (fun (f : Fin b → Last) => ∀ i, f (e i) = v i) =
      (fun f => ∀ y : {y // y ∈ S}, f y.val = newV y) := funext (fun f => propext (he f))
  rw [hP,fixedDraw_prob,show S.card = Fintype.card I from card_injectionSlots e]

/-- A literal witness succeeds with probability N^{-k}. The independent last-list
positions are distinct by the witness's injection; intermediate draws are averaged
over the actual sample space. -/
theorem witnessSuccess_prob [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)]
    [Fintype Last] [DecidableEq Last] [Nonempty Last]
    (T : SolvedTable X A Z Last) (x : X) (w : UnweightedWitness A d b k) :
    uniformProb (witnessSuccess T x w) = 1 / (Fintype.card Last : ℝ)^k := by
  classical
  rw [uniformProb_prod]
  have h (z : ∀ i, Fin b → Z i) :
      uniformProb (fun l => witnessSuccess T x w (z,l)) = 1 / (Fintype.card Last : ℝ)^k := by
    have hp := injectedDraw_prob (w.2 (Fin.last d)) (fun a =>
      T.F x a.val (fun i => z i (w.2 i.castSucc a)))
    rw [show Fintype.card {a // a ∈ w.1.val} = k by simpa using w.1.property] at hp
    exact hp
  simp only [h,uniformMean_const]

/-- Marked k-sets correspond bijectively to (k−1)-subsets of the remaining symbols. -/
noncomputable def markedSymbolSetsEquiv [Fintype A] [DecidableEq A] (a : A) (hk : 0 < k) :
    {S : Finset A // S.card = k ∧ a ∈ S} ≃
    {S // S ∈ ((Finset.univ : Finset A).erase a).powersetCard (k-1)} where
  toFun S := ⟨S.val.erase a, Finset.mem_powersetCard.mpr ⟨by
      intro x hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,Finset.mem_univ _⟩,
      by rw [Finset.card_erase_of_mem S.property.2,S.property.1]⟩⟩
  invFun S := ⟨insert a S.val,by
    obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp S.property
    have hnot : a ∉ S.val := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
    exact ⟨by rw [Finset.card_insert_of_notMem hnot,hcard]; omega, Finset.mem_insert_self _ _⟩⟩
  left_inv S := Subtype.ext (Finset.insert_erase S.property.2)
  right_inv S := by
    apply Subtype.ext
    have hsub := (Finset.mem_powersetCard.mp S.property).1
    have hnot : a ∉ S.val := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
    exact Finset.erase_insert hnot

theorem markedSymbolSets_card [Fintype A] [DecidableEq A] (a : A) (hk : 0 < k) :
    Fintype.card {S : Finset A // S.card = k ∧ a ∈ S} =
      (Fintype.card A-1).choose (k-1) := by
  classical
  rw [Fintype.card_congr (markedSymbolSetsEquiv a hk)]
  rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ]

/-- Exactly the marked witness choices: the label set contains a, and every
axis uses a separate injection of those symbols. -/
abbrev MarkedWitness (A : Type u) [DecidableEq A] (a : A) (d b k : ℕ) :=
  Σ S : {S : Finset A // S.card = k ∧ a ∈ S}, Fin (d+1) → ({c // c ∈ S.val} ↪ Fin b)

def forgetMark [DecidableEq A] {a : A} (w : MarkedWitness A a d b k) :
    UnweightedWitness A d b k :=
  ⟨⟨w.1.val,w.1.property.1⟩,w.2⟩

theorem markedWitness_card [Fintype A] [DecidableEq A] (a : A) (hk : 0 < k) :
    Fintype.card (MarkedWitness A a d b k) =
      (Fintype.card A-1).choose (k-1) * (b.descFactorial k)^(d+1) := by
  classical
  unfold MarkedWitness
  rw [Fintype.card_sigma]
  have h (S : {S : Finset A // S.card = k ∧ a ∈ S}) :
      Fintype.card (Fin (d+1) → ({c // c ∈ S.val} ↪ Fin b)) = (b.descFactorial k)^(d+1) := by
    rw [Fintype.card_fun,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
    rw [Fintype.card_coe,S.property.1]
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [markedSymbolSets_card a hk]
  norm_cast

/-- Z_{x,a}: literal number of successful k-witnesses in row x through a. -/
noncomputable def rowMarkedCount [Fintype A] [DecidableEq A]
    (T : SolvedTable X A Z Last) (x : X) (a : A) (sample : UnweightedSample Z Last b) : ℝ :=
  by classical exact ∑ w : MarkedWitness A a d b k, if witnessSuccess T x (forgetMark w) sample then 1 else 0

/-- Exact source first moment ν. -/
theorem rowMarkedCount_mean [Fintype A] [DecidableEq A] [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)]
    [Fintype Last] [DecidableEq Last] [Nonempty Last]
    (T : SolvedTable X A Z Last) (x : X) (a : A) (hk : 0 < k) :
    uniformMean (fun s : UnweightedSample Z Last b => rowMarkedCount (k:=k) T x a s) =
      ((Fintype.card A-1).choose (k-1) : ℝ) * (b.descFactorial k : ℝ)^(d+1) /
        (Fintype.card Last : ℝ)^k := by
  classical
  unfold rowMarkedCount
  rw [uniformMean_sum]
  have h (w : MarkedWitness A a d b k) :
      uniformMean (fun s => if witnessSuccess T x (forgetMark w) s then (1:ℝ) else 0) =
      1 / (Fintype.card Last : ℝ)^k := by
    simpa only [uniformProb] using witnessSuccess_prob T x (forgetMark w)
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [markedWitness_card a hk]
  push_cast
  ring

/-- Z_a, the sum of actual successful witness counts over all rows. -/
noncomputable def totalMarkedCount [Fintype X] [Fintype A] [DecidableEq A]
    (T : SolvedTable X A Z Last) (a : A) (sample : UnweightedSample Z Last b) : ℝ :=
  ∑ x, rowMarkedCount (k:=k) T x a sample

theorem totalMarkedCount_mean [Fintype X] [Fintype A] [DecidableEq A]
    [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] [Fintype Last] [DecidableEq Last] [Nonempty Last]
    (T : SolvedTable X A Z Last) (a : A) (hk : 0 < k) :
    uniformMean (fun s : UnweightedSample Z Last b => totalMarkedCount (k:=k) T a s) =
      (Fintype.card X : ℝ) * (((Fintype.card A-1).choose (k-1) : ℝ) * (b.descFactorial k : ℝ)^(d+1) /
        (Fintype.card Last : ℝ)^k) := by
  unfold totalMarkedCount
  rw [uniformMean_sum]
  simp [rowMarkedCount_mean T _ a hk]

/-- Restricting the full witness space to a distinguished symbol is exactly the
marked witness space (not a quotient or duplicated representation). -/
def markedWitnessEquiv [DecidableEq A] (a : A) :
    MarkedWitness A a d b k ≃ {w : UnweightedWitness A d b k // a ∈ w.1.val} where
  toFun w := ⟨forgetMark w,w.1.property.2⟩
  invFun w := ⟨⟨w.val.1.val,w.val.1.property,w.property⟩,w.val.2⟩
  left_inv := by rintro ⟨⟨S,hk',ha⟩,f⟩; rfl
  right_inv := by rintro ⟨⟨⟨S,hk'⟩,f⟩,ha⟩; rfl

/-- The literal successful row/witness pairs generated by one sample. -/
noncomputable def allSuccessfulWitnesses [Fintype X] [Fintype A] [DecidableEq A]
    [DecidableEq X] (T : SolvedTable X A Z Last) (sample : UnweightedSample Z Last b) :
    Finset (X × UnweightedWitness A d b k) :=
  by classical exact Finset.univ.filter fun w => witnessSuccess T w.1 w.2 sample

theorem totalMarkedCount_eq_markedWitnessCount [Fintype X] [Fintype A] [DecidableEq A]
    [DecidableEq X] (T : SolvedTable X A Z Last) (a : A) (sample : UnweightedSample Z Last b) :
    totalMarkedCount (k:=k) T a sample =
      markedWitnessCount (allSuccessfulWitnesses (k:=k) T sample) (fun w => w.2.1.val) a := by
  classical
  unfold totalMarkedCount rowMarkedCount
  rw [markedWitnessCount_eq_sum]
  unfold allSuccessfulWitnesses
  rw [Finset.sum_filter,← Finset.univ_product_univ,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_equiv (markedWitnessEquiv (d:=d) (b:=b) (k:=k) a)
    (fun w => if witnessSuccess T x (forgetMark w) sample then (1:ℝ) else 0)
    (fun w => if witnessSuccess T x w.val sample then (1:ℝ) else 0)]
  · rw [←Finset.sum_subtype (Finset.univ.filter (fun w : UnweightedWitness A d b k => a ∈ w.1.val)) (by intro w; simp) (fun w => if witnessSuccess T x w sample then (1:ℝ) else 0)]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : witnessSuccess T x w sample <;> by_cases ha : a ∈ w.1.val <;> simp [h,ha]
  · intro w; rfl

/-- Actual row selection for unweighted samples, from the marked second moment.
The expected counts are now the proven explicit source ν and μ. -/
theorem unweightedGreedy [Fintype X] [DecidableEq X] [Nonempty X] [Fintype A] [DecidableEq A]
    [Nonempty A] [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] [Fintype Last] [DecidableEq Last] [Nonempty Last]
    (T : SolvedTable X A Z Last) (hk : 0 < k) (hkb : k ≤ b) (hkr : k ≤ Fintype.card A)
    (δ C : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) (hC : 0 < C)
    (hmoment : ∀ a, uniformMean (fun s : UnweightedSample Z Last b => (totalMarkedCount (k:=k) T a s)^2) ≤
      C * ((Fintype.card X : ℝ) * (((Fintype.card A-1).choose (k-1) : ℝ) * (b.descFactorial k : ℝ)^(d+1) /
        (Fintype.card Last : ℝ)^k))^2) :
    ∃ (s : UnweightedSample Z Last b) (rows : Finset X),
      δ^2*Fintype.card A/C ≤ (coveredRows (fun x => sampleRowCover T x s) rows).card ∧
      (rows.card : ℝ)*((1-δ)*k) ≤ (coveredRows (fun x => sampleRowCover T x s) rows).card := by
  classical
  have hX : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hN : 0 < (Fintype.card Last : ℝ) := by exact_mod_cast Fintype.card_pos
  have hF : 0 < (b.descFactorial k : ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hkb
  have hchoose : 0 < ((Fintype.card A-1).choose (k-1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k-1 ≤ Fintype.card A-1)
  have hμ : 0 < (Fintype.card X : ℝ) * (((Fintype.card A-1).choose (k-1) : ℝ) *
      (b.descFactorial k : ℝ)^(d+1) / (Fintype.card Last : ℝ)^k) := by positivity
  apply greedy_selection (fun s x => sampleRowCover T x s) (fun w : X × UnweightedWitness A d b k => w.1) (fun w : X × UnweightedWitness A d b k => w.2.1.val)
    (allSuccessfulWitnesses (k:=k) T) k hk δ C _ hδ hδ' hC hμ Fintype.card_pos
  · intro s w _
    exact w.2.1.property
  · intro s w hw
    apply witnessTarget_subset_sampleRowCover
    exact (Finset.mem_filter.mp hw).2
  · intro a
    simpa only [← totalMarkedCount_eq_markedWitnessCount] using totalMarkedCount_mean (b:=b) T a hk
  · intro a
    simpa only [← totalMarkedCount_eq_markedWitnessCount] using hmoment a

end SharpSparseBases
