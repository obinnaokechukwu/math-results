module

public import DoubleCritical.RequestFamilyCriterion
import Lean.Elab.Tactic.Omega

/-! Forward request extraction from a double-critical graph with its
displayed maximal stable partition. -/
@[expose] public section
namespace DoubleCritical

universe u v
variable {V : Type u} {A : Type v}

theorem request_family_of_displayed_doubleCritical [Finite V] [Finite A]
    (F : SimpleGraph V) (Q : A→Set V)
    (htwo : ∃ a b : A, a ≠ b)
    (hdom : ∀ z : V, ∃ a : A, z ∉ Q a)
    (hG : IsDoubleCritical (extensionGraph F (fun a => (Q a)ᶜ))) :
    VertexCritical F ∧
      chi (extensionGraph F (fun a => (Q a)ᶜ)) = chi F+1 ∧
      RequestFamily92 F Q := by
  classical
  have : Finite (V ⊕ A) := by
    have := Fintype.ofFinite V
    have := Fintype.ofFinite A
    infer_instance
  let N : A→Set V := fun a => (Q a)ᶜ
  let G := extensionGraph F N
  change IsDoubleCritical G at hG
  obtain ⟨a₀,b₀,hab⟩ := htwo
  have hn (a : A) : (N a).Nonempty := by
    have hd : ∃ b : A, a ≠ b := by
      by_cases ha : a=a₀
      · exact ⟨b₀,fun he => hab (ha.symm.trans he)⟩
      · exact ⟨a₀,ha⟩
    obtain ⟨b,hb⟩ := hd
    have hneq : (Sum.inr a : V⊕A) ≠ Sum.inr b := fun he => hb (Sum.inr.inj he)
    obtain ⟨z,hz⟩ := (hG.1 (Sum.inr a) (Sum.inr b)).nonempty_neighborSet_left hneq
    cases z with
    | inl z => exact ⟨z,hz⟩
    | inr c => exact hz.elim
  have hv := vertexCritical_of_doubleCritical G hG
  have hlow : chi F ≤ chi (deleteVertices G {Sum.inr a₀}) := by
    apply chi_le_of_hom
    exact ⟨fun z => ⟨Sum.inl z,by simp⟩,fun h => h⟩
  have hu : chi G ≤ chi F+1 := extension_chi_le F N
  have ha₀ := hv.2 (Sum.inr a₀)
  have hchi : chi G=chi F+1 := by omega
  have hF : VertexCritical F := by
    obtain ⟨z,_⟩ := hn a₀
    refine ⟨⟨z⟩,?_⟩
    intro x
    obtain ⟨a,ha⟩ := hdom x
    have hpair : chi (deleteVertices G {Sum.inr a,Sum.inl x})+2=chi G :=
      hG.2 (Sum.inr a) (Sum.inl x) (show G.Adj (Sum.inr a) (Sum.inl x) from ha)
    have hle : chi (deleteVertices F {x}) ≤
        chi (deleteVertices G {Sum.inr a,Sum.inl x}) := by
      apply chi_le_of_hom
      exact ⟨extensionOldRetained a x,fun h => h⟩
    have hlo := chi_delete_singleton_bound F x
    omega
  have he : IsExtension F N :=
    ⟨⟨a₀⟩,hn,hF,hchi,fun a z hz => hG.2 (Sum.inr a) (Sum.inl z) hz⟩
  refine ⟨hF,hchi,⟨⟨a₀,b₀,hab⟩,?_,?_,?_,?_,?_⟩⟩
  · intro a b hq
    by_contra hne
    obtain ⟨C,hba,hbb⟩ := exists_optimal_blocking_only F N he a
    apply hbb b (fun he => hne he.symm)
    simpa only [Blocked,N,hq] using hba
  · intro a hq
    obtain ⟨z,hz⟩ := hn a
    exact hz (by rw [hq]; trivial)
  · intro C hs
    obtain ⟨a,ha⟩ := exists_blocked_of_extra_color F N hchi C
    have hnots := (blocked_iff_not_served C N a).mp ha
    apply hnots
    exact Eq.mpr (congrArg (fun S : Set V => Served C S) (show ((Q a)ᶜ : Set V)ᶜ = Q a from compl_compl (Q a))) (hs a)
  · intro a z hz
    have hpair : chi (deleteVertices G {Sum.inr a,Sum.inl z})+2=chi G :=
      hG.2 (Sum.inr a) (Sum.inl z) (show G.Adj (Sum.inr a) (Sum.inl z) from hz)
    have hf := hF.2 z
    rw [request_delete_cross_set] at hpair
    have heq : chi (deleteVertices G (joinVertexSet {z} {a})) =
        chi (deleteVertices F {z}) := by omega
    obtain ⟨C,hC⟩ := (request_deletion_chi_eq_iff F Q {z} {a}).mp heq
    exact ⟨C,fun b hb => hC b (fun hc => hb (Set.mem_singleton_iff.mp hc))⟩
  · intro x y ha hl
    have hpair : chi (deleteVertices G {Sum.inl x,Sum.inl y})+2=chi G :=
      hG.2 (Sum.inl x) (Sum.inl y) (show G.Adj (Sum.inl x) (Sum.inl y) from ha)
    have hf := loss_add_deleted_chi F ({x,y} : Set V)
    rw [request_delete_old_set] at hpair
    have heq : chi (deleteVertices G (joinVertexSet {x,y} (∅ : Set A))) =
        chi (deleteVertices F {x,y}) := by omega
    obtain ⟨C,hC⟩ := (request_deletion_chi_eq_iff F Q {x,y} ∅).mp heq
    exact ⟨C,fun a => hC a (Set.notMem_empty a)⟩

end DoubleCritical
