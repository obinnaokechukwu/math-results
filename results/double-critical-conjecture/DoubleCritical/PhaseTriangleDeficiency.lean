module

public import DoubleCritical.DeterministicLoss
public import DoubleCritical.TypeWitnesses
public import DoubleCritical.TihanyLossSplit
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

/-! Exact three-block triangle and phase loss one for Corollary 8.2. -/
@[expose] public section
namespace DoubleCritical

universe u v w z

theorem split82_triangle_chi {V : Type u} [Finite V] (G : SimpleGraph V)
    (x y z : V) (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    chi (G.induce ({x,y,z} : Set V)) = 3 := by
  apply le_antisymm
  · exact (chi_induce_insert_le G ({y,z} : Set V) x).trans
      (Nat.add_le_add_right (chi_induce_pair_le G y z) 1)
  · obtain ⟨C⟩ := colorable_chi (G.induce ({x,y,z} : Set V))
    let a : ({x,y,z} : Set V) := ⟨x,by simp⟩
    let b : ({x,y,z} : Set V) := ⟨y,by simp⟩
    let c : ({x,y,z} : Set V) := ⟨z,by simp⟩
    have hab : C a ≠ C b := C.valid hxy
    have hac : C a ≠ C c := C.valid hxz
    have hbc : C b ≠ C c := C.valid hyz
    have h1 : (C a).val ≠ (C b).val := fun he=>hab (Fin.ext he)
    have h2 : (C a).val ≠ (C c).val := fun he=>hac (Fin.ext he)
    have h3 : (C b).val ≠ (C c).val := fun he=>hbc (Fin.ext he)
    have h4 := (C a).isLt
    have h5 := (C b).isLt
    have h6 := (C c).isLt
    omega

namespace PhaseData

theorem split82_cross_block_bad {K : Type u} {W : Type v} {P : Type w} {B : Type z}
    [DecidableEq K] [Fintype W] [DecidableEq W] [Fintype P]
    (D : PhaseData (K×W) P B K) (hblock : D.block = Prod.fst)
    (x : K×W) (k : K) (hk : x.1≠k) :
    ∃ A : Finset W,A.card≤Fintype.card P ∧
      ∀ y : W,¬D.graph.Adj x (k,y) → y∈A := by
  classical
  let T (π : P) : Finset W :=
    Finset.univ.filter (fun y => ∃ b : B,x∈D.bin π b ∧ (k,y)∈D.bin π b)
  have hT (π : P) : (T π).card≤1 := by
    apply Finset.card_le_one.mpr
    intro y hy z hz
    obtain ⟨b,hxb,hyb⟩ := (Finset.mem_filter.mp hy).2
    obtain ⟨c,hxc,hzc⟩ := (Finset.mem_filter.mp hz).2
    have hbc : b=c := by
      by_contra h
      exact Finset.disjoint_left.mp (D.binsDisjoint π b c h) hxb hxc
    subst c
    have he : D.block (k,y)=D.block (k,z) := by rw [hblock]
    exact congrArg Prod.snd (D.binAtMostOnePerBlock π b (k,y) (k,z) hyb hzc he)
  let A := (Finset.univ : Finset P).biUnion T
  have hA : A.card≤Fintype.card P := by
    simpa only [A,Finset.card_univ,Nat.mul_one] using
      (Finset.card_biUnion_le_card_mul (Finset.univ : Finset P) T 1 (fun π _=>hT π))
  refine ⟨A,hA,?_⟩
  intro y hy
  have hn : x≠(k,y) := fun he=>hk (congrArg Prod.fst he)
  have hmarks : ¬(x∈D.marks ∧ (k,y)∈D.marks) := by
    intro hh
    have he := D.marksSameBlock x (k,y) hh.1 hh.2
    rw [hblock] at he
    exact hk he
  have hshare : ∃ π : P,∃ b : B,x∈D.bin π b ∧ (k,y)∈D.bin π b := by
    by_contra h
    exact hy ((D.adj_unmarked_pair_iff hmarks).mpr
      ⟨hn,fun π b hb=>h ⟨π,b,hb⟩⟩)
  obtain ⟨π,b,hx,hy'⟩ := hshare
  apply Finset.mem_biUnion.mpr
  exact ⟨π,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨b,hx,hy'⟩⟩⟩

theorem split82_cross_block_common_neighbor {K : Type u} {W : Type v} {P : Type w} {B : Type z}
    [DecidableEq K] [Fintype W] [DecidableEq W] [Fintype P]
    (D : PhaseData (K×W) P B K) (hblock : D.block = Prod.fst)
    (x y : K×W) (k : K) (hx : x.1≠k) (hy : y.1≠k)
    (hroom : 2*Fintype.card P<Fintype.card W) :
    ∃ z : W,D.graph.Adj x (k,z) ∧ D.graph.Adj y (k,z) := by
  classical
  obtain ⟨A,hA,hx'⟩ := D.split82_cross_block_bad hblock x k hx
  obtain ⟨B',hB,hy'⟩ := D.split82_cross_block_bad hblock y k hy
  have hs : (A∪B').card < (Finset.univ : Finset W).card := by
    have hu := Finset.card_union_le A B'
    rw [Finset.card_univ]
    omega
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hs
  refine ⟨z,?_,?_⟩
  · by_contra h
    exact hz (Finset.mem_union_left _ (hx' z h))
  · by_contra h
    exact hz (Finset.mem_union_right _ (hy' z h))

theorem split82_phase_triangle {K : Type u} {W : Type v} {P : Type w} {B : Type z}
    [Fintype K] [DecidableEq K] [Fintype W] [DecidableEq W]
    [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] [Nonempty P]
    (D : PhaseData (K×W) P B K) {p s q : ℕ}
    (H : D.Conditions p s q 3) (T : D.Types H)
    (hs : s=9*p) (hblock : D.block=Prod.fst)
    (ι : Fin 3 ↪ K) (w₀ : W) (hroom : 2*Fintype.card P<Fintype.card W) :
    ∃ C : Set (K×W),chi (D.graph.induce C)=3 ∧ loss D.graph C=1 := by
  classical
  have h01 : ι 0≠ι 1 := fun he=> (by decide : (0:Fin 3)≠1) (ι.injective he)
  have h02 : ι 0≠ι 2 := fun he=> (by decide : (0:Fin 3)≠2) (ι.injective he)
  have h12 : ι 1≠ι 2 := fun he=> (by decide : (1:Fin 3)≠2) (ι.injective he)
  let x : K×W := (ι 0,w₀)
  obtain ⟨wy,hxy,_⟩ := D.split82_cross_block_common_neighbor hblock x x (ι 1) h01 h01 hroom
  let y : K×W := (ι 1,wy)
  obtain ⟨wz,hxz,hyz⟩ := D.split82_cross_block_common_neighbor hblock x y (ι 2) h02 h12 hroom
  let z : K×W := (ι 2,wz)
  have hxya : D.graph.Adj x y := hxy
  have hxza : D.graph.Adj x z := hxz
  have hyza : D.graph.Adj y z := hyz
  let X : Finset (K×W) := {x,y,z}
  have hxyn : x≠y := D.graph.ne_of_adj hxya
  have hxzn : x≠z := D.graph.ne_of_adj hxza
  have hyzn : y≠z := D.graph.ne_of_adj hyza
  have hcard : X.card=3 := by simp [X,hxyn,hxzn,hyzn]
  have hdistinct : ∀ a∈X,∀ b∈X,a.1=b.1→a=b := by
    intro a ha b hb he
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl
    all_goals
      first
      | rfl
      | exact (h01 he).elim
      | exact (h01 he.symm).elim
      | exact (h02 he).elim
      | exact (h02 he.symm).elim
      | exact (h12 he).elim
      | exact (h12 he.symm).elim
  have hr : D.recognitionCount X≤1 := by
    unfold recognitionCount
    apply Finset.sup_le
    intro π _
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have he := (D.specialRoot π a (Finset.mem_inter.mp ha).2).trans
      (D.specialRoot π b (Finset.mem_inter.mp hb).2).symm
    rw [hblock] at he
    exact hdistinct a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1 he
  obtain ⟨π,hπ⟩ := T.eachVertexSpecial x
  have hsub : ({x}:Finset (K×W)) ⊆ X∩D.special π := by
    intro t ht
    have he : t=x := Finset.mem_singleton.mp ht
    subst t
    exact Finset.mem_inter.mpr ⟨by simp [X],hπ⟩
  have hl := (Finset.card_le_card hsub).trans (D.recognitionCount_ge X π)
  rw [Finset.card_singleton] at hl
  have hrec : D.recognitionCount X=1 := by omega
  refine ⟨(X:Set (K×W)),?_,?_⟩
  · have he : (X:Set (K×W))=({x,y,z}:Set (K×W)) := by ext t; simp [X]
    rw [he]
    exact split82_triangle_chi D.graph x y z hxya hxza hyza
  · rw [D.loss_exact H hs X hcard.le,hrec]

end PhaseData

end DoubleCritical
