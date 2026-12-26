module
public import SharpSparseBases.WeightedRobustApplications

/-! The manuscript's concrete robust two-factor group application.
Surviving pairs are actual products in an arbitrary finite group. -/
@[expose] public section
open Filter Topology Real
open scoped BigOperators
namespace SharpSparseBases

/-- Literal pair embedded into the two-coordinate grid; no intermediate axes. -/
def groupPairGrid {G : Type} (e : G≃Fin N) (p : G×G) :
    GridCell G (Fin N) (fun _ : Fin 0=>G) :=
  (p.1,Fin.elim0,e p.2)

theorem groupPairGrid_injective {G : Type} (e : G≃Fin N) :
    Function.Injective (groupPairGrid e) := by
  intro p q hp
  exact Prod.ext (congrArg (fun p : GridCell G (Fin N) (fun _ : Fin 0=>G)=>p.1) hp) (e.injective (congrArg (fun p : GridCell G (Fin N) (fun _ : Fin 0=>G)=>p.2.2) hp))

/-- Actual surviving representation families, at least c*N for each distinct
requested group element, are met by common lists with source constant. -/
theorem deleted_group_pairs_upper (G : ℕ→Type) [∀ n,Group (G n)] [∀ n,Fintype (G n)]
    [∀ n,DecidableEq (G n)]
    (A : ∀ n,Finset (G n)) (E : ∀ n,↥(A n)→Finset (G n×G n))
    (c : ℝ) (hc : 0<c) (hc1 : c≤1)
    (hpair : ∀ n a p,p∈E n a→p.1*p.2=a.val)
    (hsize : ∀ n a,c*Fintype.card (G n)≤(E n a).card)
    (hN : Tendsto (fun n=>(Fintype.card (G n):ℝ)) atTop atTop)
    (hm : ∀ᶠ n in atTop,0<(A n).card)
    (hu : Tendsto (fun n=>primeSparseU 2 (Fintype.card (G n)) (A n).card) atTop atTop)
    (hus : Tendsto (fun n=>primeSparseU 2 (Fintype.card (G n)) (A n).card/log (Fintype.card (G n):ℝ)) atTop (𝓝 0)) :
    ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ X Y : Finset (G n),
      (∀ a : ↥(A n),∃ p∈E n a,p.1∈X ∧ p.2∈Y) ∧
      ((X.card:ℝ)+Y.card)≤(1+δ)*sparseScale 2 (Fintype.card (G n)) (A n).card := by
  classical
  let N (n : ℕ) := Fintype.card (G n)
  let Z (n : ℕ) (_ : Fin 0) := G n
  let e (n : ℕ) : G n≃Fin (N n) := Fintype.equivFin (G n)
  let S (n : ℕ) : SolvedTable (G n) (↥(A n)) (Z n) (Fin (N n)) :=
    { F := fun x a z=>e n ((groupSolvedTable (G n) 0).F x a.val z)
      injective_row := fun a z _ _ h=>(groupSolvedTable (G n) 0).injective_row a.val z ((e n).injective h)
      injective_target := fun x z _ _ h=>Subtype.ext ((groupSolvedTable (G n) 0).injective_target x z ((e n).injective h))
      injective_middle := fun _ _ _ i=>Fin.elim0 i }
  let H (n : ℕ) (a : ↥(A n)) := (E n a).image (groupPairGrid (e n))
  have hs (n : ℕ) (a : ↥(A n)) : (H n a).card=(E n a).card :=
    Finset.card_image_of_injective _ (groupPairGrid_injective (e n))
  have hsub (n : ℕ) (a : ↥(A n)) : H n a⊆solvedGrid (S n) a := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    have hq' := hpair n a q hq
    apply (mem_solvedGrid _ _ _ _ _).mpr
    change e n q.2=e n ((groupSolvedTable (G n) 0).F q.1 a.val Fin.elim0)
    apply congrArg (e n)
    have hp : (groupProduct (Fin.elim0 : Fin 0→G n))=1 := by simp [groupProduct]
    simp [groupSolvedTable,hp,←hq']
  have hsize' (n : ℕ) (a : ↥(A n)) :
      c*((Fintype.card (G n):ℝ)*∏ j,Fintype.card (Z n j))≤(H n a).card := by
    simpa [hs] using hsize n a
  have hm' : ∀ᶠ n in atTop,0<Fintype.card (↥(A n)) := by simpa using hm
  have hu' : Tendsto (fun n=>primeSparseU (0+2) (N n) (Fintype.card (↥(A n)))) atTop atTop := by simpa [N] using hu
  have hus' : Tendsto (fun n=>primeSparseU (0+2) (N n) (Fintype.card (↥(A n)))/log (N n:ℝ)) atTop (𝓝 0) := by simpa [N] using hus
  have hcard (n : ℕ) : Fintype.card (G n)≤N n ∧ ∀ i,Fintype.card (Z n i)≤N n := ⟨le_rfl,fun i=>Fin.elim0 i⟩
  have hNp (n : ℕ) : 0<N n := Fintype.card_pos
  have hx : Tendsto (fun n=>log (Fintype.card (G n):ℝ)/log (N n:ℝ)) atTop (𝓝 1) := (WeightedAsymptotic.LogScale.self hN).2
  intro δ hδ
  filter_upwards [deleted_solved_representations_upper N G (fun n=>↥(A n)) Z S H c hc hc1
    hsub hsize' hNp hcard hN hx (fun i=>Fin.elim0 i) hm' hu' hus' δ hδ] with n hn
  obtain ⟨B,hcov,hcost⟩ := hn
  let Y := B.last.image (e n).symm
  refine ⟨B.rows,Y,?_,?_⟩
  · intro a
    obtain ⟨p,hp,hmeet⟩ := hcov a (Finset.mem_univ _)
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨q,hq,hmeet.1,Finset.mem_image.mpr ⟨e n q.2,hmeet.2.2,(e n).symm_apply_apply q.2⟩⟩
  · have hY : Y.card=B.last.card := Finset.card_image_of_injective _ (e n).symm.injective
    rw [hY]
    simpa [GridBox.cost,N] using hcost

end SharpSparseBases
