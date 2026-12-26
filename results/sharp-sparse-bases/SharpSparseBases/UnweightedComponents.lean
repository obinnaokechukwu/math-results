module
public import SharpSparseBases.UnweightedWitness
public import SharpSparseBases.WitnessPeeling

/-! # Actual coloured-slot overlap graph and test injectivity -/
@[expose] public section
namespace SharpSparseBases
universe u
variable {X A Last : Type u} {d b k : ℕ} {Z : Fin d→Type u}

abbrev DrawSlot (d b : ℕ) := (Fin d×Fin b) ⊕ Fin b

abbrev DrawAlphabet (Z : Fin d→Type u) (Last : Type u) : DrawSlot d b→Type u :=
  fun | .inl p => Z p.1 | .inr _ => Last

noncomputable instance [∀ i,Fintype (Z i)] [Fintype Last] (s : DrawSlot d b) :
    Fintype (DrawAlphabet Z Last s) := by cases s <;> simp only [DrawAlphabet] <;> infer_instance

instance [∀ i,Nonempty (Z i)] [Nonempty Last] (s : DrawSlot d b) :
    Nonempty (DrawAlphabet Z Last s) := by cases s <;> simp only [DrawAlphabet] <;> infer_instance

def assignmentEquiv : ((s : DrawSlot d b) → DrawAlphabet Z Last s) ≃ UnweightedSample Z Last b where
  toFun w := ⟨fun i j => w (.inl (i,j)),fun j => w (.inr j)⟩
  invFun s := fun p => match p with
    | .inl (i,j) => s.1 i j
    | .inr j => s.2 j
  left_inv w := by funext p; cases p <;> rfl
  right_inv s := by cases s; rfl

abbrev PairTest (w₁ w₂ : UnweightedWitness A d b k) :=
  ({a // a∈w₁.1.val}) ⊕ ({a // a∈w₂.1.val})

variable (w₁ w₂ : UnweightedWitness A d b k)

def pairTestTarget : PairTest w₁ w₂→A :=
  Sum.elim Subtype.val Subtype.val

def pairTestRow (x y : X) : PairTest w₁ w₂→X := Sum.elim (fun _=>x) (fun _=>y)

def pairTestPosition (t : PairTest w₁ w₂) (i : Fin (d+1)) : Fin b :=
  match t with
  | .inl a => w₁.2 i a
  | .inr a => w₂.2 i a

/-- Each test uses exactly one slot of each axis; shared slots, not coincident
sampled values, are the edges of the overlap multigraph. -/
def pairTestSlot (t : PairTest w₁ w₂) (i : Fin d ⊕ Unit) : DrawSlot d b :=
  match i with
  | .inl j => .inl (j,pairTestPosition w₁ w₂ t j.castSucc)
  | .inr _ => .inr (pairTestPosition w₁ w₂ t (Fin.last d))

def pairTestSlots (t : PairTest w₁ w₂) : Finset (DrawSlot d b) :=
  Finset.univ.image (pairTestSlot w₁ w₂ t)

theorem pairTestSlot_injective (t : PairTest w₁ w₂) : Function.Injective (pairTestSlot w₁ w₂ t) := by
  intro i j h
  cases i <;> cases j <;> simp [pairTestSlot] at h ⊢
  exact h.1

theorem pairTestSlots_card (t : PairTest w₁ w₂) : (pairTestSlots w₁ w₂ t).card = d+1 := by
  rw [pairTestSlots,Finset.card_image_of_injective _ (pairTestSlot_injective w₁ w₂ t)]
  simp

theorem pairTestSlots_inl_mem (t : PairTest w₁ w₂) (i : Fin d) :
    .inl (i,pairTestPosition w₁ w₂ t i.castSucc) ∈ pairTestSlots w₁ w₂ t :=
  Finset.mem_image.mpr ⟨.inl i,Finset.mem_univ _,rfl⟩

theorem pairTestSlots_inr_mem (t : PairTest w₁ w₂) :
    .inr (pairTestPosition w₁ w₂ t (Fin.last d)) ∈ pairTestSlots w₁ w₂ t :=
  Finset.mem_image.mpr ⟨.inr (),Finset.mem_univ _,rfl⟩

theorem pairTestSlots_inl_iff (t : PairTest w₁ w₂) (i : Fin d) (j : Fin b) :
    .inl (i,j) ∈ pairTestSlots w₁ w₂ t ↔ j = pairTestPosition w₁ w₂ t i.castSucc := by
  constructor
  · intro h
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h
    cases a with
    | inl a => simp [pairTestSlot] at ha; rw [←ha.1,ha.2]
    | inr a => simp [pairTestSlot] at ha
  · rintro rfl
    exact pairTestSlots_inl_mem w₁ w₂ t i

theorem pairTestSlots_inr_iff (t : PairTest w₁ w₂) (j : Fin b) :
    .inr j ∈ pairTestSlots w₁ w₂ t ↔ j = pairTestPosition w₁ w₂ t (Fin.last d) := by
  constructor
  · intro h
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h
    cases a with
    | inl a => simp [pairTestSlot] at ha
    | inr a => simpa [pairTestSlot,eq_comm] using ha
  · rintro rfl
    exact pairTestSlots_inr_mem w₁ w₂ t

/-- Actual success indicator for one test from the two witnesses. -/
def pairTestSuccess (T : SolvedTable X A Z Last) (x y : X) (t : PairTest w₁ w₂)
    (draw : (s : DrawSlot d b)→DrawAlphabet Z Last s) : Prop :=
  draw (.inr (pairTestPosition w₁ w₂ t (Fin.last d))) =
    T.F (pairTestRow w₁ w₂ x y t) (pairTestTarget w₁ w₂ t)
      (fun i => draw (.inl (i,pairTestPosition w₁ w₂ t i.castSucc)))

theorem pairTest_depends (T : SolvedTable X A Z Last) (x y : X) :
    TestDepends (pairTestSlots w₁ w₂) (pairTestSuccess w₁ w₂ T x y) := by
  intro t a c hac
  unfold pairTestSuccess
  rw [hac _ (pairTestSlots_inr_mem w₁ w₂ t)]
  have he : (fun i => a (.inl (i,pairTestPosition w₁ w₂ t i.castSucc))) =
      (fun i => c (.inl (i,pairTestPosition w₁ w₂ t i.castSucc))) :=
    funext (fun i => hac _ (pairTestSlots_inl_mem w₁ w₂ t i))
  rw [he]

theorem pairTest_injective (T : SolvedTable X A Z Last) (x y : X) :
    TestInjective (pairTestSlots w₁ w₂) (pairTestSuccess w₁ w₂ T x y) := by
  intro t s hs a c hac ha hc
  unfold pairTestSuccess at ha hc
  cases s with
  | inr j =>
    have hj := (pairTestSlots_inr_iff w₁ w₂ t j).mp hs
    subst j
    have he : (fun i => a (.inl (i,pairTestPosition w₁ w₂ t i.castSucc))) =
        (fun i => c (.inl (i,pairTestPosition w₁ w₂ t i.castSucc))) :=
      funext (fun i => hac _ (by simp))
    rw [he] at ha
    exact ha.trans hc.symm
  | inl p =>
    obtain ⟨i,j⟩ := p
    have hj := (pairTestSlots_inl_iff w₁ w₂ t i j).mp hs
    subst j
    let z : Tuple Z := fun k => a (.inl (k,pairTestPosition w₁ w₂ t k.castSucc))
    let z' : Tuple Z := fun k => c (.inl (k,pairTestPosition w₁ w₂ t k.castSucc))
    have he : Function.update z i (c (.inl (i,pairTestPosition w₁ w₂ t i.castSucc))) = z' := by
      funext j
      by_cases h : j=i
      · subst j; exact Function.update_self _ _ _
      · rw [Function.update_of_ne h]
        exact hac _ (fun e => h (congrArg Prod.fst (Sum.inl.inj e)))
    have ho : a (.inr (pairTestPosition w₁ w₂ t (Fin.last d))) =
        c (.inr (pairTestPosition w₁ w₂ t (Fin.last d))) := hac _ (by simp)
    have hf := ha.symm.trans (ho.trans hc)
    have hu : Function.update z i (a (.inl (i,pairTestPosition w₁ w₂ t i.castSucc))) = z :=
      Function.update_eq_self _ _
    apply T.injective_middle (pairTestRow w₁ w₂ x y t) (pairTestTarget w₁ w₂ t) z i
    change T.F _ _ (Function.update z i (a (.inl (i,pairTestPosition w₁ w₂ t i.castSucc)))) =
      T.F _ _ (Function.update z i (c (.inl (i,pairTestPosition w₁ w₂ t i.castSucc))))
    rw [hu,he]
    exact hf

/-- A slot can occur only once per witness by the injection on that axis. -/
theorem pairTest_same_left_unique (a c : {a // a∈w₁.1.val}) (s : DrawSlot d b)
    (ha : s∈pairTestSlots w₁ w₂ (.inl a)) (hc : s∈pairTestSlots w₁ w₂ (.inl c)) : a=c := by
  cases s with
  | inl p =>
    obtain ⟨i,j⟩ := p
    have h1 := (pairTestSlots_inl_iff w₁ w₂ (.inl a) i j).mp ha
    have h2 := (pairTestSlots_inl_iff w₁ w₂ (.inl c) i j).mp hc
    exact (w₁.2 i.castSucc).injective (h1.symm.trans h2)
  | inr j =>
    have h1 := (pairTestSlots_inr_iff w₁ w₂ (.inl a) j).mp ha
    have h2 := (pairTestSlots_inr_iff w₁ w₂ (.inl c) j).mp hc
    exact (w₁.2 (Fin.last d)).injective (h1.symm.trans h2)

theorem pairTest_same_right_unique (a c : {a // a∈w₂.1.val}) (s : DrawSlot d b)
    (ha : s∈pairTestSlots w₁ w₂ (.inr a)) (hc : s∈pairTestSlots w₁ w₂ (.inr c)) : a=c := by
  cases s with
  | inl p =>
    obtain ⟨i,j⟩ := p
    have h1 := (pairTestSlots_inl_iff w₁ w₂ (.inr a) i j).mp ha
    have h2 := (pairTestSlots_inl_iff w₁ w₂ (.inr c) i j).mp hc
    exact (w₂.2 i.castSucc).injective (h1.symm.trans h2)
  | inr j =>
    have h1 := (pairTestSlots_inr_iff w₁ w₂ (.inr a) j).mp ha
    have h2 := (pairTestSlots_inr_iff w₁ w₂ (.inr c) j).mp hc
    exact (w₂.2 (Fin.last d)).injective (h1.symm.trans h2)

theorem pairTest_degree_two (S : Finset (PairTest w₁ w₂)) :
    SlotDegreeTwo (pairTestSlots w₁ w₂) S := by
  classical
  intro t _ q _ r _ htq htr hqr
  rintro ⟨s,ht,hq,hr⟩
  cases t with
  | inl a =>
    cases q with
    | inl c => exact htq (congrArg Sum.inl (pairTest_same_left_unique w₁ w₂ a c s ht hq))
    | inr c =>
      cases r with
      | inl e => exact htr (congrArg Sum.inl (pairTest_same_left_unique w₁ w₂ a e s ht hr))
      | inr e => exact hqr (congrArg Sum.inr (pairTest_same_right_unique w₁ w₂ c e s hq hr))
  | inr a =>
    cases q with
    | inr c => exact htq (congrArg Sum.inr (pairTest_same_right_unique w₁ w₂ a c s ht hq))
    | inl c =>
      cases r with
      | inr e => exact htr (congrArg Sum.inr (pairTest_same_right_unique w₁ w₂ a e s ht hr))
      | inl e => exact hqr (congrArg Sum.inl (pairTest_same_left_unique w₁ w₂ c e s hq hr))

/-- Probability cost of a genuine connected test component with a private slot. -/
theorem pairComponent_private_bound [DecidableEq A] [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)]
    [Fintype Last] [Nonempty Last]
    (T : SolvedTable X A Z Last) (x y : X) (C : Finset (PairTest w₁ w₂))
    (hC : SlotConnected (pairTestSlots w₁ w₂) C)
    (t : PairTest w₁ w₂) (ht : t∈C) (s : DrawSlot d b)
    (hpriv : PrivateSlot (pairTestSlots w₁ w₂) (C.erase t) t s)
    (p : ℝ) (hp : 0≤p)
    (hmid : ∀ i,1/(Fintype.card (Z i):ℝ)≤p) (hlast : 1/(Fintype.card Last:ℝ)≤p) :
    uniformProb (fun draw => ∀ q∈C,pairTestSuccess w₁ w₂ T x y q draw) ≤ p^C.card := by
  classical
  refine peeled_success_bound (pairTestSlots w₁ w₂) _ (pairTest_depends w₁ w₂ T x y)
    (pairTest_injective w₁ w₂ T x y) p hp ?_ C ?_
  · intro i; cases i with
    | inl ij => exact hmid ij.1
    | inr j => exact hlast
  · exact slotPeels_of_private _ C hC (pairTest_degree_two w₁ w₂ C) t ht s hpriv

/-- For any connected component, dropping one test pays exactly one missing
factor of p, and the rest of the genuine tests peel. -/
theorem pairComponent_closed_bound [DecidableEq A] [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)]
    [Fintype Last] [Nonempty Last]
    (T : SolvedTable X A Z Last) (x y : X) (C : Finset (PairTest w₁ w₂))
    (hC : SlotConnected (pairTestSlots w₁ w₂) C)
    (t : PairTest w₁ w₂) (ht : t∈C)
    (p : ℝ) (hp : 0≤p)
    (hmid : ∀ i,1/(Fintype.card (Z i):ℝ)≤p) (hlast : 1/(Fintype.card Last:ℝ)≤p) :
    uniformProb (fun draw => ∀ q∈C,pairTestSuccess w₁ w₂ T x y q draw) ≤ p^(C.card-1) := by
  classical
  refine closed_success_bound (pairTestSlots w₁ w₂) _ (pairTest_depends w₁ w₂ T x y)
    (pairTest_injective w₁ w₂ T x y) p hp ?_ C hC (pairTest_degree_two w₁ w₂ C) t ht
  intro i; cases i with
  | inl ij => exact hmid ij.1
  | inr j => exact hlast

end SharpSparseBases
