module
public import Erdos1189.ReciprocalWeight
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- A strictly increasing map between finite initial intervals cannot send
an index below itself. -/
theorem strictMono_fin_index_le {a b : ℕ} (g : Fin a→Fin b) (hg:StrictMono g) :
    ∀ i:Fin a,i.val≤(g i).val := by
  have h : ∀ t (ht:t<a),t≤(g ⟨t,ht⟩).val := by
    intro t
    induction t with
    | zero => intro _; exact Nat.zero_le _
    | succ t ih =>
      intro ht
      have hp : t<a:=t.lt_succ_self.trans ht
      have h1:=ih hp
      have h2:=hg (show (⟨t,hp⟩:Fin a)<⟨t+1,ht⟩ from t.lt_succ_self)
      change (g ⟨t,hp⟩).val<(g ⟨t+1,ht⟩).val at h2
      omega
  intro i
  exact h i.val i.isLt

/-- Entry i of the sorted ambient roster is at most entry i of any actual
subset. The comparison uses the true rank map of the subset into D. -/
theorem firstElements_rank_le (D A : Finset ℕ) (hAD : A⊆D) (h : A.card≤D.card) (i:Fin A.card) :
    D.orderEmbOfCardLe h i≤A.orderEmbOfFin rfl i := by
  let u : Fin A.card→D := fun j=>⟨A.orderEmbOfFin rfl j,hAD (A.orderEmbOfFin_mem rfl j)⟩
  let g : Fin A.card→Fin D.card := fun j=>(D.orderIsoOfFin rfl).symm (u j)
  have hg : StrictMono g := by
    intro j k hjk
    apply (D.orderIsoOfFin rfl).symm.strictMono
    exact (A.orderEmbOfFin rfl).strictMono hjk
  have hi : (Fin.castLE h i : Fin D.card)≤g i := strictMono_fin_index_le g hg i
  have he : D.orderEmbOfFin rfl (g i)=A.orderEmbOfFin rfl i :=
    congrArg Subtype.val ((D.orderIsoOfFin rfl).apply_symm_apply (u i))
  change D.orderEmbOfFin rfl (Fin.castLE h i)≤A.orderEmbOfFin rfl i
  rw [←he]
  exact (D.orderEmbOfFin rfl).monotone hi

theorem reciprocalWeight_map_univ {α : Type*} [Fintype α] (e:α↪ℕ) :
    reciprocalWeight (Finset.univ.map e)=∑ i:α,(e i:ℚ)⁻¹ := by
  unfold reciprocalWeight
  rw [Finset.sum_map]

theorem reciprocalWeight_ordered (S : Finset ℕ) :
    reciprocalWeight S=∑ i:Fin S.card,((S.orderEmbOfFin rfl i):ℚ)⁻¹ :=
  (congrArg reciprocalWeight (S.map_orderEmbOfFin_univ rfl).symm).trans
    (reciprocalWeight_map_univ (S.orderEmbOfFin rfl).toEmbedding)

/-- Any actual k-subset has weight at most the first k elements, proved
by entrywise comparison of the genuine ordered rosters. -/
theorem firstElements_weight_max (D A : Finset ℕ) (hAD : A⊆D)
    (hpos : ∀ n∈D,0<n) (h : A.card≤D.card) :
    reciprocalWeight A≤reciprocalWeight (firstElements D A.card h) := by
  calc
    reciprocalWeight A=∑ i:Fin A.card,((A.orderEmbOfFin rfl i):ℚ)⁻¹ := reciprocalWeight_ordered A
    _≤∑ i:Fin A.card,((D.orderEmbOfCardLe h i):ℚ)⁻¹ := by
      apply Finset.sum_le_sum
      intro i _
      exact reciprocal_antitone (hpos _ (D.orderEmbOfCardLe_mem h i)) (firstElements_rank_le D A hAD h i)
    _=reciprocalWeight (firstElements D A.card h) := (reciprocalWeight_map_univ (D.orderEmbOfCardLe h).toEmbedding).symm

end Erdos1189
