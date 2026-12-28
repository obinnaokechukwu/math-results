module

public import DoubleCritical.CubePartition
public import DoubleCritical.ProductGraph
public import DoubleCritical.JoinExtension

/-! # Simultaneous extension §2.2: blocking and exact extra color.
For an arbitrary disjoint cube partition with at most one varying
coordinate per cell and the actual local extensions, construct the
manuscript's neighborhoods. An optimal joined coloring restricts to
optimal local palettes. Pick a blocked bit in every copy; its cell
has a globally blocked vertex. The later deletion-coloring lemmas
use this same data and the fixed-bit conflict property. -/

@[expose] public section

namespace DoubleCritical.Cube

open ProductIsolation

universe u v w
variable {V : Type u} [Fintype V]
variable {C : Type v} [Fintype C] [DecidableEq C]
variable {A : C→Type w} [∀ c,Fintype (A c)]
variable {n : ℕ}
variable (J : SimpleGraph V) (Nbit : Bool→Set V)

structure CellExtensions (J : SimpleGraph V) (Nbit : Bool→Set V) (n : ℕ) (A : C→Type w) where
  cell : C→Cell n
  cover : ∀ x : Word n,∃ c,Matches (cell c) x
  disjoint : ∀ c e,c≠e → Disjoint (cell c) (cell e)
  varyingAtMostOne : ∀ c i j,cell c i=none → cell c j=none → i=j
  nonempty : ∀ c,Nonempty (A c)
  lineNeighborhood : ∀ c,A c→Set V
  lineExtension : ∀ c i,cell c i=none → IsExtension J (lineNeighborhood c)
  pointSingleton : ∀ c,(∀ i,cell c i≠none) → Subsingleton (A c)

namespace CellExtensions

variable {J Nbit}
variable (D : CellExtensions J Nbit n A)

def localNeighborhood (a : Σ c,A c) (i : Fin n) : Set V :=
    match D.cell a.1 i with
    | some b=>Nbit b
    | none=>D.lineNeighborhood a.1 a.2

def simultaneousNeighborhood (a : Σ c,A c) : Set (Fin n×V) :=
    {z | z.2∈D.localNeighborhood a z.1}

def simultaneousGraph : SimpleGraph ((Fin n×V)⊕(Σ c,A c)) :=
    extensionGraph (copyJoin (I:=Fin n) J) D.simultaneousNeighborhood

/-- A local optimum is obtained by relabeling the actual used palette of
a global optimum; this is not an extra assumption on the global coloring. -/
noncomputable def localPaletteColoring
    (K : (copyJoin (I:=Fin n) J).Coloring (Fin (chi (copyJoin (I:=Fin n) J)))) (i : Fin n) :
    J.Coloring (copyPalette K i) :=
    SimpleGraph.Coloring.mk (fun v=>⟨K (i,v),Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩)
      (fun hadj he=>K.valid (Or.inr hadj) (congrArg Subtype.val he))

noncomputable def localOptimum
    (K : (copyJoin (I:=Fin n) J).Coloring (Fin (chi (copyJoin (I:=Fin n) J)))) (i : Fin n) :
    J.Coloring (Fin (chi J)) :=
    J.recolorOfEquiv (Fintype.equivFinOfCardEq
      (by rw [Fintype.card_coe,optimal_copy_palette K i])) (localPaletteColoring K i)

omit [Fintype C] [DecidableEq C] [(c : C) → Fintype (A c)] in
theorem all_local_blocked_implies_global (D : CellExtensions J Nbit n A)
    (K : (copyJoin (I:=Fin n) J).Coloring (Fin (chi (copyJoin (I:=Fin n) J)))) (a : Σ c,A c)
    (hlocal : ∀ i,Blocked (localOptimum K i) (fun _ : Unit=>D.localNeighborhood a i) ()) :
    Blocked K D.simultaneousNeighborhood a := by
  classical
  intro k
  obtain ⟨⟨i,v⟩,hv⟩ := optimal_surjective (copyJoin (I:=Fin n) J) K k
  let e : copyPalette K i≃Fin (chi J) := Fintype.equivFinOfCardEq
      (by rw [Fintype.card_coe,optimal_copy_palette K i])
  obtain ⟨w,hw,hcol⟩ := hlocal i (localOptimum K i v)
  have he : localPaletteColoring K i w=localPaletteColoring K i v := e.injective hcol
  exact ⟨(i,w),hw,(congrArg Subtype.val he).trans hv⟩

omit [DecidableEq C] in
theorem simultaneous_extra_color (D : CellExtensions J Nbit n A)
    (hbit : IsExtension J Nbit) :
    chi D.simultaneousGraph=chi (copyJoin (I:=Fin n) J)+1 := by
  classical
  apply extension_chi_eq_of_blocking (copyJoin (I:=Fin n) J) D.simultaneousNeighborhood
  intro K
  have hbitBlocked : ∀ i : Fin n,∃ b,Blocked (localOptimum K i) Nbit b :=
    fun i=>exists_blocked_of_extra_color J Nbit hbit.2.2.2.1 (localOptimum K i)
  choose word hword using hbitBlocked
  obtain ⟨c,hc⟩ := D.cover word
  by_cases hline : ∃ i,D.cell c i=none
  · obtain ⟨j,hj⟩ := hline
    obtain ⟨a,ha⟩ := exists_blocked_of_extra_color J (D.lineNeighborhood c)
      (D.lineExtension c j hj).2.2.2.1 (localOptimum K j)
    refine ⟨⟨c,a⟩,all_local_blocked_implies_global D K ⟨c,a⟩ ?_⟩
    intro i
    cases hi : D.cell c i with
    | none =>
      have he := D.varyingAtMostOne c i j hi hj
      subst i
      simpa [localNeighborhood,hj,Blocked] using ha
    | some b =>
      have he : word i=b := hc i b hi
      simpa [localNeighborhood,hi,Blocked,he] using hword i
  · obtain ⟨a⟩ := D.nonempty c
    refine ⟨⟨c,a⟩,all_local_blocked_implies_global D K ⟨c,a⟩ ?_⟩
    intro i
    cases hi : D.cell c i with
    | none => exact (hline ⟨i,hi⟩).elim
    | some b =>
      have he : word i=b := hc i b hi
      simpa [localNeighborhood,hi,Blocked,he] using hword i

end CellExtensions

end DoubleCritical.Cube
