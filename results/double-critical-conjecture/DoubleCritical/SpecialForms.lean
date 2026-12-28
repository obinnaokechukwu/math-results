module

public import DoubleCritical.LinearLevels
public import DoubleCritical.TwoLinearLevels
public import DoubleCritical.CycleBoundary

/-! # The 2d+1 special forms (§5.1).
We represent their supports explicitly as coordinate singletons, cyclic
adjacent pairs, and the whole index set. For d≥4 these supports are nonempty
and distinct; distinct supports provide a triangular pair of pivots. -/

@[expose] public section

namespace DoubleCritical.SpecialForms

universe u
variable {E : Type u} [Field E]
abbrev Form (d : ℕ) := Fin d ⊕ (Fin d ⊕ Unit)

def support {d : ℕ} : Form d → Finset (Fin d)
  | Sum.inl i => {i}
  | Sum.inr (Sum.inl i) => {i,finRotate d i}
  | Sum.inr (Sum.inr _) => Finset.univ

def coefficient {d : ℕ} (f : Form d) : Fin d → E :=
  fun i => if i∈support f then 1 else 0

def value {d : ℕ} (f : Form d) (x : LinearLevels.Word d E) : E :=
  LinearLevels.eval (coefficient f) x

omit [Field E] in
theorem form_count (d : ℕ) : Fintype.card (Form d)=2*d+1 := by
  simp [Form,Fintype.card_sum,two_mul,add_assoc]

omit [Field E] in
theorem rotate_ne_self {d : ℕ} (hd : 2≤d) (i : Fin d) : finRotate d i≠i := by
  let _ : NeZero d := ⟨by omega⟩
  intro he
  rw [finRotate_apply] at he
  have h : i+1=i+0 := by simpa using he
  have hz : (1:Fin d)=0 := add_left_cancel h
  have hv := congrArg Fin.val hz
  have h1 : (1:Fin d).val=1 := by
    rw [Fin.val_one' d,Nat.mod_eq_of_lt (show 1<d by omega)]
  exact Nat.one_ne_zero (h1.symm.trans (hv.trans (Fin.val_zero d)))

omit [Field E] in
theorem rotate_twice_ne_self {d : ℕ} (hd : 3≤d) (i : Fin d) :
    finRotate d (finRotate d i)≠i := by
  let _ : NeZero d := ⟨by omega⟩
  intro he
  simp only [finRotate_apply,add_assoc] at he
  have h : i+(1+1)=i+0 := by simpa using he
  have hz : ((1:Fin d)+1)=0 := add_left_cancel h
  have hv := congrArg Fin.val hz
  have h1 : (1:Fin d).val=1 := by
    rw [Fin.val_one' d,Nat.mod_eq_of_lt (show 1<d by omega)]
  have h2 : ((1:Fin d)+1).val=2 := by
    simp only [Fin.val_add,h1,Nat.mod_eq_of_lt (show 1+1<d by omega)]
  have he2 : 2=0 := h2.symm.trans (hv.trans (Fin.val_zero d))
  omega

omit [Field E] in
theorem adjacent_pair_injective {d : ℕ} (hd : 4≤d) :
    Function.Injective (fun i : Fin d => ({i,finRotate d i}:Finset (Fin d))) := by
  intro i j he
  change ({i,finRotate d i}:Finset (Fin d)) = {j,finRotate d j} at he
  by_contra hne
  have hi : i ∈ ({j,finRotate d j}:Finset (Fin d)) := by rw [← he]; simp
  have hj : j ∈ ({i,finRotate d i}:Finset (Fin d)) := by rw [he]; simp
  have hij : i=finRotate d j := Finset.mem_singleton.mp ((Finset.mem_insert.mp hi).resolve_left hne)
  have hji : j=finRotate d i := Finset.mem_singleton.mp ((Finset.mem_insert.mp hj).resolve_left (fun h => hne h.symm))
  exact rotate_twice_ne_self (by omega) i (by rw [← hji,← hij])

omit [Field E] in
theorem support_nonempty {d : ℕ} (hd : 4≤d) (f : Form d) : (support f).Nonempty := by
  cases f with
  | inl i => exact ⟨i,by simp [support]⟩
  | inr f =>
    cases f with
    | inl i => exact ⟨i,by simp [support]⟩
    | inr _ => exact ⟨⟨0,by omega⟩,Finset.mem_univ _⟩

omit [Field E] in
theorem support_injective {d : ℕ} (hd : 4≤d) :
    Function.Injective (support (d:=d)) := by
  intro f g he
  rcases f with i | f <;> rcases g with j | g
  · exact congrArg Sum.inl (Finset.singleton_inj.mp he)
  · cases g with
    | inl j =>
      have hc := congrArg Finset.card he
      change ({i}:Finset (Fin d)).card = ({j,finRotate d j}:Finset (Fin d)).card at hc
      have hp : ({j,finRotate d j}:Finset (Fin d)).card = 2 :=
        Finset.card_pair (fun h => rotate_ne_self (by omega) j h.symm)
      have hc' : 1=2 := (Finset.card_singleton i).symm.trans (hc.trans hp)
      omega
    | inr _ =>
      have hc := congrArg Finset.card he
      have hc' : 1=d := by simpa [support] using hc
      omega
  · cases f with
    | inl i =>
      have hc := congrArg Finset.card he
      change ({i,finRotate d i}:Finset (Fin d)).card = ({j}:Finset (Fin d)).card at hc
      have hp : ({i,finRotate d i}:Finset (Fin d)).card = 2 :=
        Finset.card_pair (fun h => rotate_ne_self (by omega) i h.symm)
      have hc' : 2=1 := hp.symm.trans (hc.trans (Finset.card_singleton j))
      omega
    | inr _ =>
      have hc := congrArg Finset.card he
      have hc' : d=1 := by simpa [support] using hc
      omega
  · rcases f with i | i <;> rcases g with j | j
    · exact congrArg Sum.inr (congrArg Sum.inl (adjacent_pair_injective hd he))
    · have hc := congrArg Finset.card he
      change ({i,finRotate d i}:Finset (Fin d)).card = (Finset.univ : Finset (Fin d)).card at hc
      have hp : ({i,finRotate d i}:Finset (Fin d)).card = 2 :=
        Finset.card_pair (fun h => rotate_ne_self (by omega) i h.symm)
      have hu : (Finset.univ : Finset (Fin d)).card=d := by rw [Finset.card_univ,Fintype.card_fin]
      have hc' : 2=d := hp.symm.trans (hc.trans hu)
      omega
    · have hc := congrArg Finset.card he
      change (Finset.univ : Finset (Fin d)).card = ({j,finRotate d j}:Finset (Fin d)).card at hc
      have hp : ({j,finRotate d j}:Finset (Fin d)).card = 2 :=
        Finset.card_pair (fun h => rotate_ne_self (by omega) j h.symm)
      have hu : (Finset.univ : Finset (Fin d)).card=d := by rw [Finset.card_univ,Fintype.card_fin]
      have hc' : d=2 := hu.symm.trans (hc.trans hp)
      omega
    · cases i; cases j; rfl

/-- Each form has a unit pivot from its nonempty support. -/
theorem exists_unit_pivot {d : ℕ} (hd : 4≤d) (f : Form d) :
    ∃ i, coefficient (E:=E) f i=1 := by
  obtain ⟨i,hi⟩ := support_nonempty hd f
  exact ⟨i,by simp [coefficient,hi]⟩

/-- Distinct supports give triangular pivots, after possibly swapping the
two forms. The common-level count therefore follows without determinants. -/
theorem exists_triangular_pivots {d : ℕ} (hd : 4≤d) {f g : Form d} (hfg : f≠g) :
    (∃ i j, i≠j ∧ coefficient (E:=E) f i=1 ∧ coefficient (E:=E) g i=0 ∧ coefficient (E:=E) g j=1) ∨
    (∃ i j, i≠j ∧ coefficient (E:=E) g i=1 ∧ coefficient (E:=E) f i=0 ∧ coefficient (E:=E) f j=1) := by
  classical
  have hne : support f≠support g := fun he => hfg (support_injective hd he)
  by_cases hsub : support f⊆support g
  · right
    have hns : ¬support g⊆support f := fun he => hne (Finset.Subset.antisymm hsub he)
    obtain ⟨i,hi,hni⟩ := Finset.not_subset.mp hns
    obtain ⟨j,hj⟩ := support_nonempty hd f
    exact ⟨i,j,fun he => hni (he.symm ▸ hj),by simp [coefficient,hi],by simp [coefficient,hni],by simp [coefficient,hj]⟩
  · left
    obtain ⟨i,hi,hni⟩ := Finset.not_subset.mp hsub
    obtain ⟨j,hj⟩ := support_nonempty hd g
    exact ⟨i,j,fun he => hni (he.symm ▸ hj),by simp [coefficient,hi],by simp [coefficient,hni],by simp [coefficient,hj]⟩

theorem level_size {d : ℕ} [Fintype E] [DecidableEq E] (hd : 4≤d) (f : Form d) (a : E) :
    Fintype.card {x : LinearLevels.Word d E // value f x=a}=Fintype.card E^(d-1) := by
  obtain ⟨i,hi⟩ := exists_unit_pivot (E:=E) hd f
  exact LinearLevels.level_card (coefficient f) i hi a

theorem level_intersection_le {d : ℕ} [Fintype E] [DecidableEq E] (hd : 4≤d)
    {f g : Form d} (hfg : f≠g) (a b : E) :
    Fintype.card {x : LinearLevels.Word d E // value f x=a ∧ value g x=b}≤Fintype.card E^(d-2) := by
  rcases exists_triangular_pivots (E:=E) hd hfg with h | h
  · obtain ⟨i,j,hij,hfi,hgi,hgj⟩ := h
    exact LinearLevels.two_level_card_le (coefficient f) (coefficient g) hij hfi hgi hgj a b
  · obtain ⟨i,j,hij,hgi,hfi,hfj⟩ := h
    let e : {x : LinearLevels.Word d E // value f x=a ∧ value g x=b} ≃
        {x : LinearLevels.Word d E // value g x=b ∧ value f x=a} := {
      toFun := fun x => ⟨x.val,x.property.symm⟩
      invFun := fun x => ⟨x.val,x.property.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [Fintype.card_congr e]
    exact LinearLevels.two_level_card_le (coefficient g) (coefficient f) hij hgi hfi hfj b a

end DoubleCritical.SpecialForms
