module

public import DoubleCritical.FixedPointLowerLocalSupply
public import DoubleCritical.BitPropertyJoinExact

@[expose] public section
namespace DoubleCritical.FixedPointRequests
open ProductIsolation
open scoped BigOperators

variable {V W : Type} [Fintype V] [Fintype W]

abbrev FNeeds (F : SimpleGraph V) := {X : Set V // Qualifies F X}
abbrev PNeeds (P : SimpleGraph W) :=
  {xy : W×W // P.Adj xy.1 xy.2 ∧ loss P {xy.1,xy.2}=1}

theorem all_sufficient_F_copies
    (F : SimpleGraph V) (P : SimpleGraph W) (β : W→Bool)
    (hF : VertexCritical F) (hbit : BitProperty P β) (X : Set V)
    (hX : Qualifies F X) :
    ∃ b : ℕ,∀ q : ℕ,b≤q →
      LocalCost (join F (copyJoin (I:=Fin q) P)) (joinVertexSet X ∅) := by
  classical
  let _ := Fintype.ofFinite (StarLabel F)
  let _ := Fintype.ofFinite (Optimum F)
  have hReq := lower_request_conditions F hF.1 X hX
  obtain ⟨j,_,_,_,_,hlocal⟩ := proposition41_exact_slots
    F P (⊥ : SimpleGraph PEmpty) β hF hbit (fun z=>z.elim)
    X (failureBlock F) (fun l : StarLabel F => l.val) hReq
  refine ⟨96*Fintype.card (Optimum F)*j,?_⟩
  intro q hq
  obtain ⟨A,enum,N,hN,_,hcost⟩ := hlocal q hq
  let e := fLocalIso F P q
  have ht := localCost_transport e (joinVertexSet X ∅)
    ⟨A,enum,N,hN,hcost⟩
  rwa [fLocalIso_target F P q X] at ht

theorem all_sufficient_P_copies
    (F : SimpleGraph V) (P : SimpleGraph W) (β : W→Bool)
    (hF : VertexCritical F) (hbit : BitProperty P β)
    (hSupply : EdgeRequestSupply P) (e : PNeeds P) :
    ∃ b : ℕ,∀ m : ℕ,b≤m → ∀ i : Fin (m+1),
      LocalCost (join F (copyJoin (I:=Fin (m+1)) P))
        ((fun x : W => (Sum.inr (i,x) : V⊕(Fin (m+1)×W))) '' {e.val.1,e.val.2}) := by
  classical
  obtain ⟨I,L,enumI,enumL,B,Q,hReq⟩ := hSupply e.val.1 e.val.2 e.property.1 e.property.2
  let _ : Fintype I := enumI
  let _ : Fintype L := enumL
  obtain ⟨j,_,_,_,_,hlocal⟩ := proposition41_exact_slots P P F β hbit.1 hbit hF.2
    ({e.val.1,e.val.2} : Set W) B Q hReq
  refine ⟨96*Fintype.card I*j,?_⟩
  intro m hm i
  obtain ⟨A,enum,N,hN,_,hcost⟩ := hlocal m hm
  let iso := pLocalIso F P i (otherCopiesFin i)
  have ht := localCost_transport iso (joinVertexSet ({e.val.1,e.val.2} : Set W) ∅)
    ⟨A,enum,N,hN,hcost⟩
  rwa [pLocalIso_target F P i (otherCopiesFin i)] at ht

abbrev CommonTargets (F : SimpleGraph V) (P : SimpleGraph W) (m : ℕ) :=
    FNeeds F ⊕ (Fin (m+1) × PNeeds P)

def commonTarget (F : SimpleGraph V) (P : SimpleGraph W) (m : ℕ) :
    CommonTargets F P m → Set (V⊕(Fin (m+1)×W))
  | Sum.inl X => joinVertexSet X.val ∅
  | Sum.inr (i,e) => (fun x : W => Sum.inr (i,x)) '' {e.val.1,e.val.2}

theorem all_common_target_locals
    (F : SimpleGraph V) (P : SimpleGraph W) (β : W→Bool)
    (hF : VertexCritical F) (hbit : BitProperty P β) (hSupply : EdgeRequestSupply P) :
    ∃ m : ℕ, 1≤m ∧ ∀ t : CommonTargets F P m,
      LocalCost (join F (copyJoin (I:=Fin (m+1)) P)) (commonTarget F P m t) := by
  classical
  let _ := Fintype.ofFinite (FNeeds F)
  let _ := Fintype.ofFinite (PNeeds P)
  obtain ⟨bF,hbF⟩ := finite_uniform_nat_bound (T:=FNeeds F)
    (R:=fun X q => LocalCost (join F (copyJoin (I:=Fin q) P)) (joinVertexSet X.val ∅))
    (fun X => all_sufficient_F_copies F P β hF hbit X.val X.property)
  obtain ⟨bP,hbP⟩ := finite_uniform_nat_bound (T:=PNeeds P)
    (R:=fun e m => ∀ i : Fin (m+1),
      LocalCost (join F (copyJoin (I:=Fin (m+1)) P))
        ((fun x : W => Sum.inr (i,x)) '' {e.val.1,e.val.2}))
    (all_sufficient_P_copies F P β hF hbit hSupply)
  let m := 1+bF+bP
  refine ⟨m,by dsimp [m]; omega,?_⟩
  rintro (X|⟨i,e⟩)
  · exact hbF (m+1) (by dsimp [m];omega) X
  · exact hbP m (by dsimp [m];omega) e i

theorem common_bit_extension
    (F : SimpleGraph V) (P : SimpleGraph W) (β : W→Bool)
    (hF : VertexCritical F) (hbit : BitProperty P β)
    (m : ℕ) (hm : 1≤m) :
    ∃ Nbit : Bool→Set (V⊕(Fin (m+1)×W)),
      IsExtension (join F (copyJoin (I:=Fin (m+1)) P)) Nbit := by
  classical
  let _ : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  let H := join (copyJoin (I:=Fin m) P) F
  have hH : VertexCritical H :=
    vertexCritical_join _ F (vertexCritical_copyJoin P hbit.1) hF
  have hJ : VertexCritical (join P H) := vertexCritical_join P H hbit.1 hH
  have he := bit_property_vertex_critical_join_extension P H β hbit hJ
  let i : Fin (m+1) := ⟨0,by omega⟩
  let e := pLocalIso F P i (otherCopiesFin i)
  exact ⟨transportNeighborhood e (joinExtensionNeighborhood (bitNeighborhood β)),
    isExtension_transport e _ he⟩

omit [Fintype V] [Fintype W] in
theorem common_targets_cover_F (F : SimpleGraph V) (P : SimpleGraph W) (m : ℕ)
    (X : Set V) (hX : Qualifies F X) :
    ∃ t : CommonTargets F P m, commonTarget F P m t=joinVertexSet X ∅ :=
  ⟨Sum.inl ⟨X,hX⟩,rfl⟩

theorem common_targets_cover_loss_one
    (F : SimpleGraph V) (P : SimpleGraph W)
    (hF : VertexCritical F) (hP : VertexCritical P) (m : ℕ)
    (hqual : ∀ x y : V,F.Adj x y → loss F {x,y}=1 → Qualifies F {x,y}) :
    ∀ x y : V⊕(Fin (m+1)×W),
      (join F (copyJoin (I:=Fin (m+1)) P)).Adj x y →
      loss (join F (copyJoin (I:=Fin (m+1)) P)) {x,y}=1 →
      ∃ t : CommonTargets F P m, commonTarget F P m t={x,y} := by
  classical
  let K := copyJoin (I:=Fin (m+1)) P
  have hK : VertexCritical K := vertexCritical_copyJoin P hP
  have hemptyF : loss F ∅ = 0 := by simp [loss,chi_delete_empty]
  have hemptyK : loss K ∅ = 0 := by simp [loss,chi_delete_empty]
  have hcross (x : V) (y : Fin (m+1)×W) :
      loss (join F K) {Sum.inl x,Sum.inr y}=2 := by
    have he : ({Sum.inl x,Sum.inr y} : Set (V⊕(Fin (m+1)×W)))=joinVertexSet {x} {y} := by
      ext z;cases z <;> simp [joinVertexSet]
    rw [he,loss_join]
    have h₁ := hF.2 x
    have h₂ := hK.2 y
    unfold loss
    omega
  rintro (x|x) (y|y) ha hl
  · have he : ({Sum.inl x,Sum.inl y} : Set (V⊕(Fin (m+1)×W)))=joinVertexSet {x,y} ∅ := by
      ext z;cases z <;> simp [joinVertexSet]
    rw [he,loss_join,hemptyK,Nat.add_zero] at hl
    obtain ⟨t,ht⟩ := common_targets_cover_F F P m {x,y} (hqual x y ha hl)
    exact ⟨t,ht.trans he.symm⟩
  · rw [hcross x y] at hl
    omega
  · have he : ({Sum.inr x,Sum.inl y} : Set (V⊕(Fin (m+1)×W)))={Sum.inl y,Sum.inr x} := by
      ext z;simp [or_comm]
    rw [he,hcross y x] at hl
    omega
  · have he : ({Sum.inr x,Sum.inr y} : Set (V⊕(Fin (m+1)×W)))=joinVertexSet ∅ {x,y} := by
      ext z;cases z <;> simp [joinVertexSet]
    rw [he,loss_join,hemptyF,Nat.zero_add] at hl
    obtain ⟨i,u,v,hx,hy,huv,hLoss⟩ := copyJoin_loss_one_targets P hP x y ha hl
    refine ⟨Sum.inr (i,⟨(u,v),huv,hLoss⟩),?_⟩
    rw [hx,hy]
    ext z
    simp [commonTarget]

end DoubleCritical.FixedPointRequests
