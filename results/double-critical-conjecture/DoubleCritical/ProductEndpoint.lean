module

public import DoubleCritical.ProductDeletion
public import DoubleCritical.JoinExtension
public import DoubleCritical.CopyJoinLoss
import Lean.Elab.Tactic.Omega

/-! Proposition 4.1: endpoint-deletion coloring of the actual stable
product extension. The private product is deleted, and a single old
vertex is deleted. The tagged palette permits an inactive product to
use a retained class in any disagreeing actual bit slot, including the
slot where the old vertex was deleted. An active surviving product
uses a served class of its label in the distinguished factor. -/
@[expose] public section
namespace DoubleCritical.ProductIsolation

open DoubleCritical.PrivateCover
open scoped BigOperators

variable {V W E L : Type*} [Fintype V] [Fintype W] [Fintype E]
variable {b ell : ℕ} {width : Fin b→ℕ}
variable (S : ReportSystem L b ell width)
variable (Q : L→Set V) (β : W→Bool) (extra : ℕ)
variable (F : SimpleGraph V) (P : SimpleGraph W) (H : SimpleGraph E)

def productOldDeleted {extra : ℕ} (X : Set V) (Y : Slots width extra→Set W) (Z : Set E) :
    Set (OldVertices V W E width extra) :=
  joinVertexSet X (joinVertexSet {z | z.2∈Y z.1} Z)

omit [Fintype V] [Fintype W] [Fintype E] in
/-- The actual incidence word controls all surviving active products.
The local deletion palettes are glued directly; their color tags are
disjoint across every factor. No new color is introduced. -/
theorem endpoint_palette_coloring
    (a : ProductVertex S) (w : ∀ g,Word (width g))
    (X : Set V) (Y : Slots width extra→Set W) (Z : Set E)
    (CF : (deleteVertices F X).Coloring (Fin (chi (deleteVertices F X))))
    (CP : ∀ i : Slots width extra,
      (deleteVertices P (Y i)).Coloring (Fin (chi (deleteVertices P (Y i)))))
    (CH : (deleteVertices H Z).Coloring (Fin (chi (deleteVertices H Z))))
    (hactive : ∀ p : ProductVertex S,p≠a → Active p.val w →
      ServedAfterDeletion CF (Q (label S p.val)))
    (hbit : ∀ g k,ServedAfterDeletion (CP (Sum.inl ⟨g,k⟩)) (bitNeighborhood β (w g k))) :
    (deleteVertices (realizedGraph S Q β extra F P H)
      (joinVertexSet (productOldDeleted X Y Z) {a})).Colorable
      (chi (deleteVertices F X)+
        (∑ i : Slots width extra,chi (deleteVertices P (Y i)))+chi (deleteVertices H Z)) := by
  classical
  let R : Set (OldVertices V W E width extra) := productOldDeleted X Y Z
  let K := Fin (chi (deleteVertices F X)) ⊕
    ((Σ i : Slots width extra,Fin (chi (deleteVertices P (Y i)))) ⊕
      Fin (chi (deleteVertices H Z)))
  let oldCol : (Rᶜ : Set (OldVertices V W E width extra))→K :=
    fun z => match z with
    | ⟨Sum.inl v,hv⟩ => Sum.inl (CF ⟨v,hv⟩)
    | ⟨Sum.inr (Sum.inl (i,x)),hx⟩ => Sum.inr (Sum.inl ⟨i,CP i ⟨x,hx⟩⟩)
    | ⟨Sum.inr (Sum.inr x),hx⟩ => Sum.inr (Sum.inr (CH ⟨x,hx⟩))
  have oldValid : ∀ x y : (Rᶜ : Set (OldVertices V W E width extra)),
      (deleteVertices (productBase width extra F P H) R).Adj x y →
      oldCol x≠oldCol y := by
    rintro ⟨x|⟨⟨i,x⟩|x⟩,hx⟩ ⟨y|⟨⟨j,y⟩|y⟩,hy⟩ hadj hcol
    · exact CF.valid (v:=⟨x,hx⟩) (w:=⟨y,hy⟩) hadj (Sum.inl.inj hcol)
    · cases hcol
    · cases hcol
    · cases hcol
    · have eqij : i=j := congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj hcol))
      subst j
      rcases hadj with hn|ha
      · exact hn rfl
      · exact (CP i).valid (v:=⟨x,hx⟩) (w:=⟨y,hy⟩) ha (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj (Sum.inr.inj hcol))).2)
    · cases (Sum.inr.inj hcol)
    · cases hcol
    · cases (Sum.inr.inj hcol)
    · exact CH.valid (v:=⟨x,hx⟩) (w:=⟨y,hy⟩) hadj (Sum.inr.inj (Sum.inr.inj hcol))
  let oldC : (deleteVertices (productBase width extra F P H) R).Coloring K :=
    SimpleGraph.Coloring.mk oldCol (fun h => oldValid _ _ h)
  have canColor (p : ({a}ᶜ : Set (ProductVertex S))) :
      ∃ c : K,∀ z : (Rᶜ : Set (OldVertices V W E width extra)),
        z.val∈productNeighbors (E:=E) S Q β extra p.val → oldC z≠c := by
    by_cases hp : Active p.val.val w
    · obtain ⟨v,hv⟩ := hactive p.val (fun h => ((Set.mem_compl_iff _ _).mp p.property) (Set.mem_singleton_iff.mpr h)) hp
      refine ⟨Sum.inl (CF v),?_⟩
      rintro ⟨x|x,hx⟩ hadj hcol
      · exact hadj (hv ⟨x,hx⟩ (Sum.inl.inj hcol))
      · rcases x with ⟨i,x⟩|x <;> cases hcol
    · obtain ⟨g,k,hno⟩ := inactive_bit_nonadjacent (E:=E) S Q β extra p.val w hp
      let i : Slots width extra := Sum.inl ⟨g,k⟩
      obtain ⟨v,hv⟩ := hbit g k
      refine ⟨Sum.inr (Sum.inl ⟨i,CP i v⟩),?_⟩
      rintro ⟨x|x,hx⟩ hadj hcol
      · cases hcol
      · rcases x with ⟨j,x⟩|x
        · have e : j=i := congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj hcol))
          subst j
          have hc : CP i ⟨x,hx⟩=CP i v :=
            eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj (Sum.inr.inj hcol))).2
          exact hno x (hv ⟨x,hx⟩ hc) hadj
        · cases (Sum.inr.inj hcol)
  choose c hc using canColor
  obtain ⟨col⟩ := extend_after_deletion R ({a} : Set (ProductVertex S)) oldC c hc
  have hcard : Fintype.card K =
      chi (deleteVertices F X)+(∑ i : Slots width extra,chi (deleteVertices P (Y i)))+
        chi (deleteVertices H Z) := by
    simp [K,Fintype.card_sigma,Nat.add_assoc]
  rw [← hcard]
  exact col.colorable


omit [Fintype V] in
/-- Restore a deleted vertex alone, preserving every served retained
class. Vertex-criticality identifies the resulting palette exactly
with the intact chromatic number. -/
theorem restore_served_optimum {G : SimpleGraph V} (hG : VertexCritical G) (z : V)
    (C : (deleteVertices G {z}).Coloring (Fin (chi (deleteVertices G {z})))) :
    ∃ D : G.Coloring (Fin (chi G)),
      ∀ T : Set V,ServedAfterDeletion C T → Served D T := by
  classical
  let e : (Fin (chi (deleteVertices G {z})) ⊕ Fin 1) ≃ Fin (chi G) :=
    Fintype.equivFinOfCardEq (by simpa using hG.2 z)
  let D := G.recolorOfEquiv e (restoreOne G z C)
  refine ⟨D,?_⟩
  intro T hT
  obtain ⟨v,hv⟩ := hT
  have hvz : v.val≠z := fun h => ((Set.mem_compl_iff _ _).mp v.property) (Set.mem_singleton_iff.mpr h)
  refine ⟨v.val,?_⟩
  intro x hx
  have he : restoreOne G z C x=restoreOne G z C v.val := e.injective hx
  change (if h : x = z then Sum.inr (0 : Fin 1)
      else Sum.inl (C ⟨x, by simpa using h⟩)) =
    (if h : v.val = z then Sum.inr (0 : Fin 1)
      else Sum.inl (C ⟨v.val, by simp⟩)) at he
  by_cases hxz : x=z
  · rw [dite_eq_left hxz, dite_eq_right hvz] at he
    cases he
  · rw [dite_eq_right hxz, dite_eq_right hvz] at he
    exact hv ⟨x,by simpa using hxz⟩ (Sum.inl.inj he)

/-- Restrict a served intact optimum to the empty-deletion subtype and
relabel the unchanged number of colors. -/
theorem empty_deleted_optimum_served {U : Type*} [Finite U] (G : SimpleGraph U)
    (C : G.Coloring (Fin (chi G))) :
    ∃ D : (deleteVertices G (∅:Set U)).Coloring (Fin (chi (deleteVertices G ∅))),
      ∀ T : Set U,Served C T → ServedAfterDeletion D T := by
  classical
  let e : Fin (chi G) ≃ Fin (chi (deleteVertices G ∅)) :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_fin,chi_delete_empty])
  let D := (deleteVertices G ∅).recolorOfEquiv e
    (SimpleGraph.Coloring.mk (fun x=>C x.val) (fun h he=>C.valid h he))
  refine ⟨D,?_⟩
  intro T hT
  obtain ⟨x,hx⟩ := hT
  exact ⟨⟨x,by simp⟩,fun y hy=>hx y.val (e.injective hy)⟩

omit [Fintype V] in
/-- For an incident edge whose old endpoint is outside F, the original
proper-set condition supplies an F vertex excluded from the label.
Use the genuine incidence transversal after deleting that vertex,
then restore it alone. No assumption that an intact optimum serves
a whole obstruction transversal is made. -/
theorem intact_incidence_transversal (hF : VertexCritical F)
    (X : Set V) (hReq : RequestConditions F X S.blocks Q)
    (l : L) :
    ∃ D : Set L,l∈D ∧ Transversal S.blocks D ∧
      ∃ C : F.Coloring (Fin (chi F)),
        ∀ k∈D,k≠l → Served C (Q k) := by
  obtain ⟨z,hz⟩ := hReq.proper l
  obtain ⟨D,hl,hD,C,hC⟩ := hReq.incidences l z hz
  obtain ⟨C',hC'⟩ := restore_served_optimum hF z C
  exact ⟨D,hl,hD,C',fun k hk hn=>hC' _ (hC k hk hn)⟩


/-- A single actual old endpoint determines exactly one local deletion. -/
def endpointF {extra : ℕ} (z : OldVertices V W E width extra) : Set V :=
  match z with
  | Sum.inl x => {x}
  | Sum.inr _ => ∅

def endpointP {extra : ℕ} (z : OldVertices V W E width extra) (i : Slots width extra) : Set W :=
  match z with
  | Sum.inr (Sum.inl (j,x)) => if i=j then {x} else ∅
  | _ => ∅

def endpointH {extra : ℕ} (z : OldVertices V W E width extra) : Set E :=
  match z with
  | Sum.inr (Sum.inr x) => {x}
  | _ => ∅

omit [Fintype V] [Fintype W] [Fintype E] in
theorem endpoint_deleted_set (z : OldVertices V W E width extra) :
    productOldDeleted (endpointF z) (endpointP z) (endpointH z) = {z} := by
  classical
  ext x
  rcases z with z|⟨⟨j,z⟩|z⟩ <;>
    rcases x with x|⟨⟨i,x⟩|x⟩ <;>
    simp [productOldDeleted,joinVertexSet,endpointF,endpointP,endpointH,Prod.ext_iff]

omit [Fintype W] [Fintype E] in
/-- Supply the exact F palette and transversal for either kind of
endpoint: F itself or another constituent factor. -/
theorem endpoint_F_palette (hF : VertexCritical F)
    {X : Set V} (hReq : RequestConditions F X S.blocks Q)
    (a : ProductVertex S) (z : OldVertices V W E width extra)
    (hz : z∈productNeighbors S Q β extra a) :
    ∃ D : Set L,label S a.val∈D ∧ Transversal S.blocks D ∧
      ∃ C : (deleteVertices F (endpointF z)).Coloring (Fin (chi (deleteVertices F (endpointF z)))),
        ∀ k∈D,k≠label S a.val → ServedAfterDeletion C (Q k) := by
  rcases z with x|z
  · exact hReq.incidences (label S a.val) x hz
  · obtain ⟨D,hl,hD,C,hC⟩ := intact_incidence_transversal S Q F hF X hReq (label S a.val)
    obtain ⟨C',hC'⟩ := empty_deleted_optimum_served F C
    exact ⟨D,hl,hD,C',fun k hk hn=>hC' _ (hC k hk hn)⟩

omit [Fintype V] [Fintype W] [Fintype E] in
/-- A private word with a prescribed deleted bit, where that bit
actually exists. All other old endpoints impose no bit restriction. -/
theorem endpoint_incidence_word (he : 3≤ell) (hb : 0<b)
    (a : ProductVertex S) (z : OldVertices V W E width extra)
    (hz : z∈productNeighbors S Q β extra a)
    (D : Set L) (hD : Transversal S.blocks D) (hl : label S a.val∈D) :
    ∃ w : ∀ g,Word (width g),
      (∀ p : ProductVertex S,p≠a → Active p.val w →
        label S p.val∈D ∧ label S p.val≠label S a.val) ∧
      (∀ g k x,z=Sum.inr (Sum.inl (Sum.inl ⟨g,k⟩,x)) → w g k=β x) := by
  classical
  have bare : ∃ w : ∀ g,Word (width g),
      ∀ p : ProductVertex S,p≠a → Active p.val w →
        label S p.val∈D ∧ label S p.val≠label S a.val := by
    let g : Fin b := ⟨0,hb⟩
    let k : Fin (width g) := ⟨0,S.positive g⟩
    obtain ⟨v,hv⟩ := exists_permitted (a.val.factors g) k
    obtain ⟨w,_,_,hw⟩ := incidence_word S he a.val a.property D hD hl g k v hv
    exact ⟨w,fun p hp ha=>hw p.val p.property ha (fun h=>hp (Subtype.ext h))⟩
  rcases z with x|⟨⟨⟨g,k⟩|j,x⟩|x⟩
  · obtain ⟨w,hw⟩ := bare
    exact ⟨w,hw,by intro g k y h; cases h⟩
  · have hv : Permits (a.val.factors g) k (β x) := hz
    obtain ⟨w,_,hwbit,hw⟩ := incidence_word S he a.val a.property D hD hl g k (β x) hv
    refine ⟨w,fun p hp ha=>hw p.val p.property ha (fun h=>hp (Subtype.ext h)),?_⟩
    intro g' k' y h
    have hs := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))
    have hg := Sigma.mk.inj_iff.mp (Sum.inl.inj hs.1)
    have hgi := hg.1
    subst g'
    have hk : k=k' := eq_of_heq hg.2
    subst k'
    have hxy := hs.2
    subst y
    exact hwbit
  · obtain ⟨w,hw⟩ := bare
    exact ⟨w,hw,by intro g k y h; cases h⟩
  · obtain ⟨w,hw⟩ := bare
    exact ⟨w,hw,by intro g k y h; cases h⟩

omit [Fintype V] [Fintype E] in
/-- Every ordinary bit slot has the chosen served class after the
actual endpoint deletion. If the slot is the deleted one, the word
agrees with its old vertex's type, so the deletion part of BitProperty
supplies the nonempty retained class. Surplus copies need no class. -/
theorem endpoint_bit_palettes (hbit : BitProperty P β)
    (z : OldVertices V W E width extra) (w : ∀ g,Word (width g))
    (hword : ∀ g k x,z=Sum.inr (Sum.inl (Sum.inl ⟨g,k⟩,x)) → w g k=β x) :
    ∃ CP : ∀ i : Slots width extra,
      (deleteVertices P (endpointP z i)).Coloring (Fin (chi (deleteVertices P (endpointP z i)))),
      ∀ g k,ServedAfterDeletion (CP (Sum.inl ⟨g,k⟩)) (bitNeighborhood β (w g k)) := by
  classical
  let part : Slots width extra → Bool := fun i =>
    match i with
    | Sum.inl ⟨g,k⟩ => w g k
    | Sum.inr _ => false
  have each (i : Slots width extra) :
      ∃ C : (deleteVertices P (endpointP z i)).Coloring (Fin (chi (deleteVertices P (endpointP z i)))),
        ∀ g k,i=Sum.inl ⟨g,k⟩ →
          ServedAfterDeletion C (bitNeighborhood β (part i)) := by
    by_cases hd : ∃ x,z=Sum.inr (Sum.inl (i,x))
    · obtain ⟨x,rfl⟩ := hd
      have hy : endpointP (Sum.inr (Sum.inl (i,x)) : OldVertices V W E width extra) i={x} := by simp [endpointP]
      cases i with
      | inl t =>
        rcases t with ⟨g,k⟩
        have hb : β x=w g k := (hword g k x rfl).symm
        rw [hy]
        obtain ⟨C,hC⟩ := hbit.2.2.2 (w g k) x hb
        exact ⟨C,fun _ _ _=>hC⟩
      | inr j =>
        rw [hy]
        obtain ⟨C⟩ := colorable_chi (deleteVertices P {x})
        exact ⟨C,by intro g k h; cases h⟩
    · have hy : endpointP z i=∅ := by
        rcases z with x|⟨⟨j,x⟩|x⟩
        · rfl
        · have hn : i≠j := fun e=>hd ⟨x,by rw [e]⟩
          simp [endpointP,hn]
        · rfl
      rw [hy]
      obtain ⟨C,hC⟩ := empty_deleted_optimum_served P (chooseIntactBitColoring hbit (part i))
      exact ⟨C,fun _ _ _=>hC _ (chosenIntactBitServed hbit (part i))⟩
  choose CP hCP using each
  exact ⟨CP,fun g k=>hCP (Sum.inl ⟨g,k⟩) g k rfl⟩


/-- Optional H may be empty; the actual single-deletion condition is
all that is used on it. F supplies the nonempty old base. -/
theorem productBase_vertexCritical (hF : VertexCritical F) (hP : VertexCritical P)
    (hH : ∀ x : E,chi (deleteVertices H {x})+1=chi H) :
    VertexCritical (productBase width extra F P H) := by
  classical
  obtain ⟨x⟩ := hF.1
  refine ⟨⟨Sum.inl x⟩,?_⟩
  intro z
  rcases z with x|⟨⟨i,x⟩|x⟩
  · change chi (deleteVertices (join F (join (copyJoin P) H)) {Sum.inl x})+1=_
    simp only [chi_delete_join_singleton_left,productBase,chi_join]
    have hc := hF.2 x
    omega
  · change chi (deleteVertices (join F (join (copyJoin P) H)) {Sum.inr (Sum.inl (i,x))})+1=_
    rw [chi_delete_join_singleton_right,chi_delete_join_singleton_left,productBase,chi_join,chi_join]
    have hc := copyJoin_delete_singleton P hP (i,x)
    omega
  · change chi (deleteVertices (join F (join (copyJoin P) H)) {Sum.inr (Sum.inr x)})+1=_
    rw [chi_delete_join_singleton_right,chi_delete_join_singleton_right,productBase,chi_join,chi_join]
    have hc := hH x
    omega

theorem endpoint_palette_budget (hF : VertexCritical F) (hP : VertexCritical P)
    (hH : ∀ x : E,chi (deleteVertices H {x})+1=chi H)
    (z : OldVertices V W E width extra) :
    (chi (deleteVertices F (endpointF z))+
      (∑ i : Slots width extra,chi (deleteVertices P (endpointP z i)))+
      chi (deleteVertices H (endpointH z)))+1 =
      chi (productBase width extra F P H) := by
  classical
  rw [productBase,chi_join,chi_join,chi_copyJoin]
  rcases z with x|⟨⟨j,x⟩|x⟩
  · simp only [endpointF,endpointP,endpointH,chi_delete_empty,Finset.sum_const,
      Finset.card_univ,Nat.nsmul_eq_mul]
    have hc := hF.2 x
    omega
  · let Y : Slots width extra→Set W := endpointP (Sum.inr (Sum.inl (j,x)) : OldVertices V W E width extra)
    have hsum : (∑ i : Slots width extra,chi (deleteVertices P (Y i)))+1 =
        Fintype.card (Slots width extra)*chi P := by
      calc
        _ = ∑ i : Slots width extra, (chi (deleteVertices P (Y i)) + if i=j then 1 else 0) := by
          simp [Finset.sum_add_distrib]
        _ = ∑ _i : Slots width extra,chi P := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases h : i=j
          · subst i
            have hY : Y j = ({x} : Set W) := by
              change (if j=j then {x} else ∅)=_
              exact ite_eq_left rfl
            have hnum : (if j=j then (1 : ℕ) else 0)=1 := ite_eq_left rfl
            rw [hY,hnum]
            exact hP.2 x
          · have hY : Y i = (∅ : Set W) := by
              change (if i=j then {x} else ∅)=_
              exact ite_eq_right h
            have hnum : (if i=j then (1 : ℕ) else 0)=0 := ite_eq_right h
            rw [hY,hnum,Nat.add_zero,chi_delete_empty]
        _ = _ := by simp
    change chi (deleteVertices F ∅)+(∑ i,chi (deleteVertices P (Y i)))+
      chi (deleteVertices H ∅)+1=_
    rw [chi_delete_empty,chi_delete_empty]
    omega
  · simp only [endpointF,endpointP,endpointH,chi_delete_empty,Finset.sum_const,
      Finset.card_univ,Nat.nsmul_eq_mul]
    have hc := hH x
    omega

/-- All four old endpoint locations are covered. The chosen palette
has exactly one fewer color than the old base, and two fewer than
the realized extension, so this proves the actual edge-deletion
condition (not merely a feasible local coloring). -/
theorem realized_endpoint_critical (he : 3≤ell) (hb : 0<b) (hbl : b<ell)
    (hF : VertexCritical F) (hbit : BitProperty P β)
    (hH : ∀ x : E,chi (deleteVertices H {x})+1=chi H)
    {X : Set V} (hReq : RequestConditions F X S.blocks Q)
    (a : ProductVertex S) (z : OldVertices V W E width extra)
    (hz : z∈productNeighbors S Q β extra a) :
    chi (deleteVertices (realizedGraph S Q β extra F P H) {Sum.inr a,Sum.inl z})+2 =
      chi (realizedGraph S Q β extra F P H) := by
  classical
  obtain ⟨D,hl,hD,CF,hCF⟩ := endpoint_F_palette S Q β extra F hF hReq a z hz
  obtain ⟨w,hw,hwbit⟩ := endpoint_incidence_word S Q β extra he hb a z hz D hD hl
  obtain ⟨CP,hCP⟩ := endpoint_bit_palettes β extra P hbit z w hwbit
  obtain ⟨CH⟩ := colorable_chi (deleteVertices H (endpointH z))
  have hcol := endpoint_palette_coloring S Q β extra F P H a w
    (endpointF z) (endpointP z) (endpointH z) CF CP CH
    (fun p hp ha=>hCF (label S p.val) (hw p hp ha).1 (hw p hp ha).2) hCP
  rw [endpoint_deleted_set] at hcol
  have heq : joinVertexSet ({z} : Set (OldVertices V W E width extra)) ({a}:Set (ProductVertex S)) =
      {Sum.inr a,Sum.inl z} := by
    ext v
    cases v <;> simp [joinVertexSet]
  rw [heq] at hcol
  have hcost := endpoint_palette_budget (width:=width) (extra:=extra) F P H hF hbit.1 hH z
  have hextra := realized_chi_extra S hbl Q β extra F P H hbit hReq.obstruction
  let : Finite (ProductVertex S) :=
    Finite.of_injective (fun p : ProductVertex S => p.val) Subtype.val_injective
  let : Fintype (ProductVertex S) := Fintype.ofFinite _
  let : Fintype (OldVertices V W E width extra ⊕ ProductVertex S) := inferInstance
  let : Finite (OldVertices V W E width extra ⊕ ProductVertex S) := Finite.of_fintype _
  exact endpoint_critical_of_colorable _ (k:=
    chi (deleteVertices F (endpointF z))+
      (∑ i : Slots width extra,chi (deleteVertices P (endpointP z i)))+
      chi (deleteVertices H (endpointH z))) (by omega) hcol

/-- The full Proposition 4.1 graph-theoretic conclusion for the actual
chosen report system. The only construction inputs are the manuscript
request conditions and the genuine reporting system from Lemma 3.1.
No endpoint condition, target cost, or extra chromatic color is assumed. -/
theorem realized_extension_and_target_cost (he : 3≤ell) (hb : 0<b) (hbl : b<ell)
    (hF : VertexCritical F) (hbit : BitProperty P β)
    (hH : ∀ x : E,chi (deleteVertices H {x})+1=chi H)
    (X : Set V) (hReq : RequestConditions F X S.blocks Q) :
    IsExtension (productBase width extra F P H) (productNeighbors (E:=E) S Q β extra) ∧
      chi (deleteVertices (realizedGraph S Q β extra F P H)
        (joinVertexSet (joinVertexSet X ∅) ∅)) =
      chi (deleteVertices (productBase width extra F P H) (joinVertexSet X ∅)) := by
  classical
  have hVC := productBase_vertexCritical (width:=width) (extra:=extra) F P H hF hbit.1 hH
  have hextra := realized_chi_extra S hbl Q β extra F P H hbit hReq.obstruction
  obtain ⟨C⟩ := colorable_chi (productBase width extra F P H)
  obtain ⟨a,_⟩ := realized_blocking S hbl Q β extra F P H hbit hReq.obstruction C
  refine ⟨⟨⟨a⟩,fun p=>product_has_neighbor S Q β extra hReq.proper p,hVC,hextra,
    fun a z hz=>realized_endpoint_critical S Q β extra F P H he hb hbl hF hbit hH hReq a z hz⟩,?_⟩
  obtain ⟨CF,D,hD,hserv⟩ := hReq.target
  have hcol := target_coloring S (by omega : 0<ell) Q β extra F P H hbit X CF D hD hserv
  have hbase : chi (deleteVertices (productBase width extra F P H) (joinVertexSet X ∅)) =
      chi (deleteVertices F X)+Fintype.card (Slots width extra)*chi P+chi H := by
    rw [productBase,chi_delete_join,chi_delete_empty,chi_join,chi_copyJoin]
    omega
  let : Finite (ProductVertex S) :=
    Finite.of_injective (fun p : ProductVertex S => p.val) Subtype.val_injective
  let : Fintype (ProductVertex S) := Fintype.ofFinite _
  let : Fintype (OldVertices V W E width extra ⊕ ProductVertex S) := inferInstance
  let : Finite (OldVertices V W E width extra ⊕ ProductVertex S) := Finite.of_fintype _
  let : Finite ((joinVertexSet (joinVertexSet X ∅) ∅)ᶜ :
      Set (OldVertices V W E width extra ⊕ ProductVertex S)) :=
    Finite.of_injective (fun p => p.val) Subtype.val_injective
  apply le_antisymm
  · rw [hbase]
    exact (chi_le_iff_colorable _ _).mpr hcol
  · apply chi_le_of_hom
    exact ⟨fun x=>⟨Sum.inl x.val,x.property⟩,fun h=>h⟩

end DoubleCritical.ProductIsolation
