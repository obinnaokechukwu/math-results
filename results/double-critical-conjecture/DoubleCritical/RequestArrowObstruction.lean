module

public import DoubleCritical.Extension
public import Mathlib.Data.Finset.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Logic.Relation
import Lean.Elab.Tactic.Omega

/-! # Common-neighbor classes and the arrow obstruction (manuscript §9.3). -/

@[expose] public section

namespace DoubleCritical

universe u v
variable {V : Type u} {A : Type v}

/-- After deleting an edge saving two colors, every remaining optimal class
has a common neighbor of its endpoints. The palette size n is explicit:
chi G = n+2 makes any such n-coloring optimal. -/
theorem commonNeighbor_of_two_color_loss (G : SimpleGraph V) [Finite V]
    {x y : V} (hadj : G.Adj x y) {n : ℕ} (hchi : chi G = n + 2)
    (C : (deleteVertices G {x,y}).Coloring (Fin n)) (i : Fin n) :
    ∃ w : ({x,y}ᶜ : Set V), C w = i ∧ G.Adj x w.val ∧ G.Adj y w.val := by
  classical
  by_contra hn
  have hxy : x ≠ y := G.ne_of_adj hadj
  let K : Finset (Fin n) := Finset.univ.erase i
  let rcol : ({x,y}ᶜ : Set V) → K ⊕ Fin 2 :=
    fun z => if h : C z = i then
      if G.Adj x z.val then Sum.inr 1 else Sum.inr 0
    else Sum.inl ⟨C z, Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩⟩
  have hproper (a b : ({x,y}ᶜ : Set V)) (hab : G.Adj a.val b.val)
      (he : rcol a = rcol b) : False := by
    by_cases ha : C a = i
    · by_cases hb : C b = i
      · exact C.valid hab (ha.trans hb.symm)
      · by_cases hx : G.Adj x a.val
        · simp [rcol,ha,hb,hx] at he
        · simp [rcol,ha,hb,hx] at he
    · by_cases hb : C b = i
      · by_cases hx : G.Adj x b.val
        · simp [rcol,ha,hb,hx] at he
        · simp [rcol,ha,hb,hx] at he
      · have hh : (Sum.inl (⟨C a,Finset.mem_erase.mpr ⟨ha,Finset.mem_univ _⟩⟩ : K) : K ⊕ Fin 2) =
            Sum.inl (⟨C b,Finset.mem_erase.mpr ⟨hb,Finset.mem_univ _⟩⟩ : K) :=
          by simpa only [rcol,dite_eq_right ha,dite_eq_right hb] using he
        exact C.valid hab
          (congrArg (fun k : K => k.val) (Sum.inl.inj hh))
  have hleft (a : ({x,y}ᶜ : Set V)) (he : rcol a = Sum.inr 0) :
      ¬ G.Adj x a.val := by
    intro ha
    by_cases hc : C a = i
    · simp [rcol,hc,ha] at he
    · simp [rcol,hc] at he
  have hright (a : ({x,y}ᶜ : Set V)) (he : rcol a = Sum.inr 1) :
      ¬ G.Adj y a.val := by
    intro ha
    by_cases hc : C a = i
    · by_cases hx : G.Adj x a.val
      · exact hn ⟨a,hc,hx,ha⟩
      · simp [rcol,hc,hx] at he
    · simp [rcol,hc] at he
  let col : V → K ⊕ Fin 2 :=
    fun z => if hx : z = x then Sum.inr 0 else
      if hy : z = y then Sum.inr 1
      else rcol ⟨z,by simp [hx,hy]⟩
  have col_x : col x = Sum.inr 0 := by simp [col]
  have col_y : col y = Sum.inr 1 := by simp [col,hxy.symm]
  have col_other (a : V) (ha : a ≠ x) (hb : a ≠ y) :
      col a = rcol ⟨a,by simp [ha,hb]⟩ := by
    simp only [col,dite_eq_right ha,dite_eq_right hb]
  let D : G.Coloring (K ⊕ Fin 2) := SimpleGraph.Coloring.mk col (by
    intro a b hab he
    by_cases hax : a = x
    · by_cases hbx : b = x
      · exact G.ne_of_adj hab (hax.trans hbx.symm)
      · by_cases hby : b = y
        · rw [hax,hby,col_x,col_y] at he
          exact (by decide : (0 : Fin 2) ≠ 1) (Sum.inr.inj he)
        · rw [hax,col_x,col_other b hbx hby] at he
          exact hleft ⟨b,by simp [hbx,hby]⟩ he.symm (hax ▸ hab)
    · by_cases hbx : b = x
      · by_cases hay : a = y
        · rw [hay,hbx,col_y,col_x] at he
          exact (by decide : (1 : Fin 2) ≠ 0) (Sum.inr.inj he)
        · rw [hbx,col_x,col_other a hax hay] at he
          exact hleft ⟨a,by simp [hax,hay]⟩ he (hbx ▸ hab.symm)
      · by_cases hay : a = y
        · by_cases hby : b = y
          · exact G.ne_of_adj hab (hay.trans hby.symm)
          · rw [hay,col_y,col_other b hbx hby] at he
            exact hright ⟨b,by simp [hbx,hby]⟩ he.symm (hay ▸ hab)
        · by_cases hby : b = y
          · rw [hby,col_y,col_other a hax hay] at he
            exact hright ⟨a,by simp [hax,hay]⟩ he (hby ▸ hab.symm)
          · rw [col_other a hax hay,col_other b hbx hby] at he
            exact hproper ⟨a,by simp [hax,hay]⟩ ⟨b,by simp [hbx,hby]⟩ hab he)
  have hK : K.card = n-1 := by
    change (Finset.univ.erase i).card = n-1
    rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
  have hle : chi G ≤ K.card + 2 := by
    simpa using chi_le_of_coloring G D
  have hp := i.isLt
  omega

/-- Literal optimal-coloring form of the common-neighbor fact. -/
theorem commonNeighbor_of_doubleCritical_edge (G : SimpleGraph V) [Finite V]
    (h : IsDoubleCritical G) {x y : V} (hadj : G.Adj x y)
    (C : (deleteVertices G {x,y}).Coloring
      (Fin (chi (deleteVertices G {x,y}))))
    (i : Fin (chi (deleteVertices G {x,y}))) :
    ∃ w : ({x,y}ᶜ : Set V), C w = i ∧ G.Adj x w.val ∧ G.Adj y w.val :=
  commonNeighbor_of_two_color_loss G hadj (h.2 x y hadj).symm C i

/-- An optimum of F-z in which every color has a neighbor of z in S. -/
def RequestClassCondition (F : SimpleGraph V) (S : Set V) (z : V) : Prop :=
  ∃ C : (deleteVertices F {z}).Coloring (Fin (chi (deleteVertices F {z}))),
    ∀ i : Fin (chi (deleteVertices F {z})),
      ∃ w : ({z}ᶜ : Set V), C w = i ∧ w.val ∈ S ∧ F.Adj z w.val

/-- The arrow means precisely that every optimum has a class with singleton
intersection {w} with the original neighborhood of z. The explicit witness
prevents an empty intersection from being mistaken for a singleton. -/
def RequestArrow (F : SimpleGraph V) (z w : V) : Prop :=
  ∀ C : (deleteVertices F {z}).Coloring (Fin (chi (deleteVertices F {z}))),
    ∃ i : Fin (chi (deleteVertices F {z})),
      (∃ y : ({z}ᶜ : Set V), y.val = w ∧ C y = i ∧ F.Adj z y.val) ∧
      ∀ y : ({z}ᶜ : Set V), C y = i → F.Adj z y.val → y.val = w

def RequestArrowsStronglyConnected (F : SimpleGraph V) : Prop :=
  ∀ z w : V, Relation.ReflTransGen (RequestArrow F) z w

/-- Restrict the optimal incident-edge deletion coloring to F-z. All common
neighbors of the old vertex z and the new vertex a must be old vertices. -/
theorem extension_request_class_condition (F : SimpleGraph V) [Finite V] [Finite A]
    (N : A → Set V) (h : IsExtension F N) (a : A) {z : V} (hz : z ∈ N a) :
    RequestClassCondition F (N a) z := by
  have : Finite (V ⊕ A) := by
    have := Fintype.ofFinite V
    have := Fintype.ofFinite A
    infer_instance
  let W := extensionGraph F N
  let n := chi (deleteVertices F {z})
  have hw : chi W = n + 2 := by
    have ht := h.2.2.1.2 z
    have he := h.2.2.2.1
    change chi W = chi F + 1 at he
    change chi (deleteVertices F {z}) + 1 = chi F at ht
    dsimp [n]
    omega
  have ha : W.Adj (Sum.inr a) (Sum.inl z) := hz
  have hc : chi (deleteVertices W {Sum.inr a,Sum.inl z}) = n := by
    have he := h.2.2.2.2 a z hz
    change chi (deleteVertices W {Sum.inr a,Sum.inl z}) + 2 = chi W at he
    omega
  have hcol : (deleteVertices W {Sum.inr a,Sum.inl z}).Colorable n := by
    rw [← hc]
    exact colorable_chi _
  obtain ⟨D⟩ := hcol
  let C : (deleteVertices F {z}).Coloring (Fin n) :=
    SimpleGraph.Coloring.mk (fun x => D (extensionOldRetained a z x))
      (fun hab => D.valid hab)
  refine ⟨C,?_⟩
  intro i
  obtain ⟨w,hwi,hwa,hwz⟩ := commonNeighbor_of_two_color_loss W ha hw D i
  cases htag : w.val with
  | inl x =>
    have hne : x ≠ z := by
      intro he
      subst x
      apply w.property
      exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr htag))
    have hret : extensionOldRetained a z ⟨x,fun he => hne (Set.mem_singleton_iff.mp he)⟩ = w :=
      Subtype.ext htag.symm
    have hN : x ∈ N a := by
      change W.Adj (Sum.inr a) w.val at hwa
      rw [htag] at hwa
      exact hwa
    have hF : F.Adj z x := by
      change W.Adj (Sum.inl z) w.val at hwz
      rw [htag] at hwz
      exact hwz
    refine ⟨⟨x,fun he => hne (Set.mem_singleton_iff.mp he)⟩,?_,hN,hF⟩
    change D (extensionOldRetained a z ⟨x,fun he => hne (Set.mem_singleton_iff.mp he)⟩) = i
    rw [hret]
    exact hwi
  | inr b =>
    rw [htag] at hwa
    change False at hwa
    exact False.elim hwa

/-- Degree in F[S], expressed by the exact finite cardinality of the set
of neighbors in S. One distinct representative is selected per color. -/
theorem request_class_condition_degree (F : SimpleGraph V) [Finite V]
    (hF : VertexCritical F) (S : Set V) {z : V}
    (h : RequestClassCondition F S z) :
    chi F - 1 ≤ Nat.card {w : V // w ∈ S ∧ F.Adj z w} := by
  classical
  obtain ⟨C,hC⟩ := h
  choose w hwc hwS hwN using hC
  let f : Fin (chi (deleteVertices F {z})) → {w : V // w ∈ S ∧ F.Adj z w} :=
    fun i => ⟨(w i).val,hwS i,hwN i⟩
  have hf : Function.Injective f := by
    intro i j he
    have he0 : (w i).val = (w j).val :=
      congrArg (fun x : {w : V // w ∈ S ∧ F.Adj z w} => x.val) he
    have he1 : w i = w j := Subtype.ext he0
    exact (hwc i).symm.trans ((congrArg (fun x : ({z}ᶜ : Set V) => C x) he1).trans (hwc j))
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card (α:=Fin (chi (deleteVertices F {z}))),Fintype.card_fin] at hc
  have ht := hF.2 z
  omega

theorem request_class_condition_arrow (F : SimpleGraph V) (S : Set V) {z w : V}
    (h : RequestClassCondition F S z) (ha : RequestArrow F z w) :
    w ∈ S := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨i,_,hi⟩ := ha C
  obtain ⟨y,hyc,hyS,hyN⟩ := hC i
  rw [← hi y hyc hyN]
  exact hyS

theorem request_arrow_reachable_closed (F : SimpleGraph V) (S : Set V)
    (hS : ∀ z ∈ S, ∀ w, RequestArrow F z w → w ∈ S)
    {z w : V} (hz : z ∈ S) (hw : Relation.ReflTransGen (RequestArrow F) z w) :
    w ∈ S := by
  induction hw with
  | refl => exact hz
  | tail _ harrow ih => exact hS _ ih _ harrow

theorem request_arrows_strong_closed_univ (F : SimpleGraph V) (S : Set V)
    (hS : S.Nonempty) (hclosed : ∀ z ∈ S, ∀ w, RequestArrow F z w → w ∈ S)
    (hstrong : RequestArrowsStronglyConnected F) : S = Set.univ := by
  obtain ⟨z,hz⟩ := hS
  apply Set.eq_univ_of_forall
  intro w
  exact request_arrow_reachable_closed F S hclosed hz (hstrong z w)

/-- All conclusions of Lemma 9.3 for any stable extension with distinct
proper requests and at least two new vertices. -/
theorem lemma93_extension_arrows (F : SimpleGraph V) [Finite V] [Finite A]
    (N : A → Set V) (h : IsExtension F N) (hdistinct : Function.Injective N)
    (htwo : ∃ a b : A, a ≠ b) :
    (∀ a : A, ∀ z ∈ N a, RequestClassCondition F (N a) z) ∧
    (∀ a : A, ∀ z ∈ N a, chi F - 1 ≤ Nat.card {w : V // w ∈ N a ∧ F.Adj z w}) ∧
    (∀ a : A, ∀ z ∈ N a, ∀ w, RequestArrow F z w → w ∈ N a) ∧
    ¬ RequestArrowsStronglyConnected F := by
  have hclasses (a : A) (z : V) (hz : z ∈ N a) :=
    extension_request_class_condition F N h a hz
  have hclosed (a : A) (z : V) (hz : z ∈ N a) (w : V)
      (harrow : RequestArrow F z w) : w ∈ N a :=
    request_class_condition_arrow F (N a) (hclasses a z hz) harrow
  refine ⟨hclasses,?_,hclosed,?_⟩
  · intro a z hz
    exact request_class_condition_degree F h.2.2.1 (N a) (hclasses a z hz)
  · intro hstrong
    obtain ⟨a,b,hab⟩ := htwo
    apply hab (hdistinct ?_)
    exact (request_arrows_strong_closed_univ F (N a) (h.2.1 a)
      (hclosed a) hstrong).trans
      (request_arrows_strong_closed_univ F (N b) (h.2.1 b)
        (hclosed b) hstrong).symm

end DoubleCritical
