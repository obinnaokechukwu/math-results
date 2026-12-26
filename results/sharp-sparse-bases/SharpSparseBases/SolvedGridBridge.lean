module
public import SharpSparseBases.PrimeConsumers
public import SharpSparseBases.SparseBoxConsequences
public import SharpSparseBases.WeightedGridThinning

/-! Exact solved-table request families and full collision normalization.
This bridge does not assume or prove the ultimate weighted upper estimate. -/
@[expose] public section
open Filter Topology Real
open scoped BigOperators
namespace SharpSparseBases

theorem primeSparseU_eq_sparseU (h N m : ℕ) :
    primeSparseU h N m=sparseU h (N:ℝ) (m:ℝ) := rfl

theorem sparseScale_eq_sparseValue (h N m : ℕ) :
    sparseScale h N m=sparseValue h (N:ℝ) (m:ℝ) := rfl

universe u
variable {d : ℕ} {X A Y : Type u} {Z : Fin d→Type u}
  [Fintype X] [∀ i,Fintype (Z i)] [DecidableEq X] [DecidableEq Y] [∀ i,DecidableEq (Z i)]

/-- The actual graph of the solved coordinate for a target. -/
def solvedGrid (T : SolvedTable X A Z Y) (a : A) : Finset (GridCell X Y Z) :=
  Finset.univ.image (fun p : X × Tuple Z ↦ (p.1,p.2,T.F p.1 a p.2))

@[simp] theorem mem_solvedGrid (T : SolvedTable X A Z Y) (a : A) (x : X) (z : Tuple Z) (y : Y) :
    (x,z,y)∈solvedGrid T a ↔ y=T.F x a z := by
  classical
  constructor
  · intro h
    obtain ⟨⟨x',z'⟩,_,he⟩ := Finset.mem_image.mp h
    have hxyz : x'=x ∧ z'=z ∧ T.F x' a z'=y := by simpa only [Prod.mk.injEq] using he
    obtain ⟨hx,hz,hy⟩ := hxyz
    rw [hx,hz] at hy
    exact hy.symm
  · intro h
    subst y
    exact Finset.mem_image.mpr ⟨(x,z),Finset.mem_univ _,rfl⟩

theorem solvedGrid_card (T : SolvedTable X A Z Y) (a : A) :
    (solvedGrid T a).card=Fintype.card X*∏ i,Fintype.card (Z i) := by
  classical
  unfold solvedGrid
  rw [Finset.card_image_of_injective]
  · simp
  · intro p q he
    exact Prod.ext (congrArg (fun r : GridCell X Y Z ↦ r.1) he) (congrArg (fun r : GridCell X Y Z ↦ r.2.1) he)

theorem solvedGrid_partialLatin (T : SolvedTable X A Z Y) : PartialGridLatin (solvedGrid T) := by
  classical
  constructor
  · intro a x z y y' h h'
    exact (mem_solvedGrid _ _ _ _ _).mp h |>.trans ((mem_solvedGrid _ _ _ _ _).mp h').symm
  · intro a x x' z y h h'
    exact T.injective_row a z (((mem_solvedGrid _ _ _ _ _).mp h).symm.trans ((mem_solvedGrid _ _ _ _ _).mp h'))
  · intro a x y z z' i h h' hz
    have he : Function.update z i (z' i)=z' := by
      funext j; by_cases hj : j=i
      · subst j; simp
      · rw [Function.update_of_ne hj]; exact hz j hj
    apply T.injective_middle x a z i
    change T.F x a (Function.update z i (z i))=T.F x a (Function.update z i (z' i))
    have hs : Function.update z i (z i)=z := by
      funext j; by_cases hj : j=i
      · subst j; simp
      · rw [Function.update_of_ne hj]
    rw [hs,he]
    exact ((mem_solvedGrid _ _ _ _ _).mp h).symm.trans ((mem_solvedGrid _ _ _ _ _).mp h')

/-- Every coordinate deletion is injective on the actual graph of one target.
The proof uses only the three separate injectivity fields of the table. -/
theorem solvedGrid_linePacking (T : SolvedTable X A Z Y) (a : A) :
    LinePacking (fun i=>gridDelete (X:=X) (Y:=Y) (Z:=Z) i) (solvedGrid T a) := by
  classical
  have H := solvedGrid_partialLatin T
  intro i p hp q hq he
  have eqAt (j : Fin (d+2)) (hj : j≠i) : gridCellTuple p j=gridCellTuple q j :=
    congrFun he ⟨j,hj⟩
  have rowEq (h : (0:Fin (d+2))≠i) : p.1=q.1 := by simpa using eqAt 0 h
  have lastEq (h : Fin.last (d+1)≠i) : p.2.2=q.2.2 := by simpa using eqAt (Fin.last (d+1)) h
  have midEq (j : Fin d) (h : j.castSucc.succ≠i) : p.2.1 j=q.2.1 j := by simpa using eqAt j.castSucc.succ h
  have hi : i=0 ∨ i=Fin.last (d+1) ∨ ∃ k : Fin d,i=k.castSucc.succ := by
    refine Fin.cases (Or.inl rfl) (fun j=>?_) i
    refine Fin.lastCases ?_ (fun k=>Or.inr (Or.inr ⟨k,rfl⟩)) j
    exact Or.inr (Or.inl (Fin.succ_last _))
  rcases hi with rfl | rfl | ⟨k,rfl⟩
  ·
    have hz : p.2.1=q.2.1 := funext fun j=>midEq j (by simp)
    have hy : p.2.2=q.2.2 := lastEq (by simp)
    have hq' : (q.1,p.2.1,p.2.2)∈solvedGrid T a := by rw [hz,hy]; exact hq
    exact Prod.ext (H.row_unique a _ _ _ _ hp hq') (Prod.ext hz hy)
  · have hx : p.1=q.1 := rowEq (by simp)
    have hz : p.2.1=q.2.1 := funext fun k=>midEq k (by simp)
    have hq' : (p.1,p.2.1,q.2.2)∈solvedGrid T a := by rw [hx,hz]; exact hq
    exact Prod.ext hx (Prod.ext hz (H.last_unique a _ _ _ _ hp hq'))
  · have hx : p.1=q.1 := rowEq (by
      intro he; have h := congrArg Fin.val he; change 0=k.val+1 at h; omega)
    have hy : p.2.2=q.2.2 := lastEq (by
      intro he; have h := congrArg Fin.val he; change d+1=k.val+1 at h; omega)
    have hq' : (p.1,q.2.1,p.2.2)∈solvedGrid T a := by rw [hx,hy]; exact hq
    have hmid (l : Fin d) (hl : l≠k) : p.2.1 l=q.2.1 l :=
      midEq l (by simpa using hl)
    have hmidk := H.middle_unique a _ _ _ _ k hp hq' hmid
    exact Prod.ext hx (Prod.ext (funext fun l => by
      by_cases hl : l=k
      · subst l; exact hmidk
      · exact hmid l hl) hy)

/-- Thus the uniform graph distribution has the literal source collision
probability 1/V, with V the product of row and intermediate sizes. -/
theorem solvedGrid_uniform_collision (T : SolvedTable X A Z Y) (a : A)
    [Nonempty X] [∀ i,Nonempty (Z i)] :
    ∃ μ : GridCell X Y Z→ℝ,RequestMass (solvedGrid T a) μ ∧
      ∀ i,collisionProbability (fun j=>gridDelete (X:=X) (Y:=Y) (Z:=Z) j) (solvedGrid T a) μ i=
        1/((Fintype.card X*∏ j,Fintype.card (Z j):ℕ):ℝ) := by
  classical
  have hNE : (solvedGrid T a).Nonempty := by
    let x : X := Classical.choice inferInstance
    let z : Tuple Z := fun i=>Classical.choice inferInstance
    exact ⟨(x,z,T.F x a z),(mem_solvedGrid _ _ _ _ _).mpr rfl⟩
  obtain ⟨μ,hμ,hc⟩ := uniformLinePacking_collision _ _ _ (Finset.Subset.refl _)
    (solvedGrid_linePacking T a) hNE
  exact ⟨μ,hμ,fun i=>by rw [hc i,solvedGrid_card]⟩

theorem solvedGrid_cover_iff (T : SolvedTable X A Z Y) (R : Finset X) (M : Box Z) (L : Finset Y)
    (a : A) :
    (∃ x∈R,∃ z : Tuple Z,(∀ i,z i∈M i) ∧ T.F x a z∈L) ↔
    (∃ x∈R,∃ z : Tuple Z,(∀ i,z i∈M i) ∧ ∃ y∈L,(x,z,y)∈solvedGrid T a) := by
  constructor
  · rintro ⟨x,hx,z,hz,hy⟩
    exact ⟨x,hx,z,hz,_,hy,(mem_solvedGrid _ _ _ _ _).mpr rfl⟩
  · rintro ⟨x,hx,z,hz,y,hy,hm⟩
    exact ⟨x,hx,z,hz,(mem_solvedGrid _ _ _ _ _).mp hm ▸ hy⟩

end SharpSparseBases
