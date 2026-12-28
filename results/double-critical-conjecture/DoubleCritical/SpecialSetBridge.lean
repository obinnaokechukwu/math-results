module

public import DoubleCritical.SpecialSetConstruction

/-! # Global interface to the bin construction and recognition count.
This connects the actual ternary block certificate to PhaseData's
vertex and phase types. Bins and their probability estimates remain
separate obligations. -/

@[expose] public section

namespace DoubleCritical.SpecialForms

universe u
variable {B : Type u} [Fintype B] [DecidableEq B]
variable {d : ℕ} {b₀ : B} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))} {h : ℕ}
variable (A : SpecialSetCertificate b₀ M C h)

abbrev Vertices (B : Type u) (d : ℕ) := B×TernaryWord d
abbrev Phases (B : Type u) (d : ℕ) := B×TernaryLevel d

namespace SpecialSetCertificate

def special (π : Phases B d) : Finset (Vertices B d) :=
    globalSpecial A.localSet π

def globalMarks (_A : SpecialSetCertificate b₀ M C h) : Finset (Vertices B d) := M.map (tag b₀)

omit [Fintype B] [DecidableEq B] in
theorem special_root (π : Phases B d) {x : Vertices B d} (hx : x∈A.special π) :
    x.1=π.1 := ((global_membership A.localSet π x).mp hx).1

omit [Fintype B] [DecidableEq B] in
theorem special_card (π : Phases B d) : (A.special π).card=3^(d-1) :=
    global_special_size A.localSet _ A.localSize π

omit [Fintype B] [DecidableEq B] in
theorem global_marks_card (A : SpecialSetCertificate b₀ M C h) : A.globalMarks.card=M.card := Finset.card_map _

omit [Fintype B] [DecidableEq B] in
theorem global_marks_same_block {x y : Vertices B d} (hx : x∈A.globalMarks) (hy : y∈A.globalMarks) :
    x.1=y.1 := by
  obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hy
  rfl

theorem special_ordered_pair (hd : 4≤d) {x y : Vertices B d} (hne : x≠y) :
    2≤(Finset.univ.filter (fun π : Phases B d => x∈A.special π ∧ y∉A.special π)).card := by
  classical
  let _ : Nontrivial (TernaryWord d) :=
    ⟨⟨fun _=>0,fun _=>1,fun he=>zero_ne_one (congrFun he ⟨0,by omega⟩)⟩⟩
  exact global_ordered_pair A.localSet A.rootSeparation hne

omit [Fintype B] in
theorem special_sparse (hpos : h<3^(d-1)) {π ρ : Phases B d} (hne : π≠ρ) :
    (A.special π∩A.special ρ).card<3^(d-1)-h :=
    global_sparse_intersection A.localSet _ _ hpos A.rootSparse hne

omit [DecidableEq B] in
theorem global_phase_count : Fintype.card (Phases B d) = Fintype.card B*(6*d+3) := by
  rw [Fintype.card_prod,level_count,ternary_card]
  ring

omit [Fintype B] in
theorem lifted_intersection_card (X : Finset (TernaryWord d)) (π : Phases B d) :
    ((X.map (tag b₀))∩A.special π).card=
    if π.1=b₀ then (X∩A.localSet b₀ π.2).card else 0 := by
  classical
  rcases π with ⟨b,i⟩
  by_cases hb:b=b₀
  · subst b
    simp only [special,globalSpecial]
    rw [← Finset.map_inter,Finset.card_map,ite_true]
  · rw [ite_eq_right hb]
    have hem : (X.map (tag b₀))∩A.special (b,i)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨w,_,he⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hx).1
      have hr := A.special_root (b,i) (Finset.mem_inter.mp hx).2
      exact hb (hr.symm.trans (congrArg Prod.fst he).symm)
    simp [hem]

theorem global_special_trace_loss (hhered : ∀ X∈C,∀ Y,Y⊆X → Y∈C)
    (X : Finset (TernaryWord d)) (hX : X⊆M) :
    traceLoss A.special (X.map (tag b₀))=faceLoss C X := by
  classical
  have hlocal := A.certificate_trace_loss hhered X hX
  rw [← hlocal]
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro π _
    rw [A.lifted_intersection_card X π]
    by_cases hb:π.1=b₀
    · rw [ite_eq_left hb]
      exact Finset.le_sup (f:=fun i => (X∩A.localSet b₀ i).card) (Finset.mem_univ π.2)
    · simp [hb]
  · apply Finset.sup_le_iff.mpr
    intro i _
    apply Finset.le_sup_of_le (b:=(b₀,i)) (Finset.mem_univ _)
    rw [A.lifted_intersection_card X (b₀,i),ite_eq_left rfl]

end SpecialSetCertificate

end DoubleCritical.SpecialForms
