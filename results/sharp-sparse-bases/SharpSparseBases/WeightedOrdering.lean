module
public import SharpSparseBases.WeightedMatchPolynomial

@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.WeightedMarked

abbrev DistWitness (b l:ℕ) := Σ D : {D:Finset (Fin b) // D.card=l+1}, ↥D.val

abbrev WitnessOrdering {b l:ℕ} (d:DistWitness b l) :=
  Fin l ↪ ↥(d.1.val.erase d.2.val)

theorem embedding_subtype_heq {A B:Type*} {s t:Finset B} (h:s=t)
    (e:A↪↥s) (e':A↪↥t) (hv:∀a,(e a).val=(e' a).val) : HEq e e' := by
  subst t
  exact heq_of_eq (Function.Embedding.ext fun a=>Subtype.ext (hv a))

/-- An ordered embedding is exactly one occurrence and an ordering of its
undistinguished slots. No sample positions are identified by column values. -/
noncomputable def embeddingOrderingEquiv (b l:ℕ) :
    (Option (Fin l) ↪ Fin b) ≃ (Σ d:DistWitness b l,WitnessOrdering d) := by
  classical
  let img (f:Option (Fin l) ↪ Fin b) : {D:Finset (Fin b) // D.card=l+1} :=
    ⟨injectionSlots f,by simp⟩
  let dist (f:Option (Fin l) ↪ Fin b) : (img f).val :=
    ⟨f none,Finset.mem_map.mpr ⟨none,Finset.mem_univ _,rfl⟩⟩
  let ord (f:Option (Fin l) ↪ Fin b) : WitnessOrdering ⟨img f,dist f⟩ :=
    ⟨fun i=>⟨f (some i),Finset.mem_erase.mpr ⟨fun h=>(Option.some_ne_none _ (f.injective h)),
      Finset.mem_map.mpr ⟨some i,Finset.mem_univ _,rfl⟩⟩⟩,
      fun i j h=>Option.some.inj (f.injective (congrArg Subtype.val h))⟩
  let inv (d:DistWitness b l) (e:WitnessOrdering d) : Option (Fin l) ↪ Fin b :=
    ⟨fun i=>Option.rec d.2.val (fun j=>(e j).val) i,by
      intro i j h
      cases i <;> cases j
      · rfl
      · exact ((Finset.mem_erase.mp (e _).prop).1 h.symm).elim
      · exact ((Finset.mem_erase.mp (e _).prop).1 h).elim
      · exact congrArg some (e.injective (Subtype.ext h))⟩
  refine ⟨fun f=>⟨⟨img f,dist f⟩,ord f⟩,fun p=>inv p.1 p.2,?_,?_⟩
  · intro f
    ext i
    cases i <;> rfl
  · rintro ⟨⟨⟨D,hD⟩,i⟩,e⟩
    let f := inv ⟨⟨D,hD⟩,i⟩ e
    have hi : (img f).val=D := by
      apply Finset.eq_of_subset_of_card_le
      · intro q hq
        obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hq
        cases j
        · exact i.prop
        · exact (Finset.mem_erase.mp (e _).prop).2
      · rw [hD,(img f).prop]
    have hD' : img f=⟨D,hD⟩ := Subtype.ext hi
    have hd : (⟨img f,dist f⟩ : DistWitness b l)=⟨⟨D,hD⟩,i⟩ := by
      apply Sigma.ext hD'
      apply (Subtype.heq_iff_coe_eq (fun q=>by simp [hi])).mpr
      rfl
    apply Sigma.ext hd
    -- The remaining embedding values are unchanged under the dependent transport.
    apply embedding_subtype_heq
    · change (img f).val.erase i.val = D.erase i.val
      rw [hi]
    · intro j
      rfl

theorem witnessOrdering_card {b l:ℕ} (d:DistWitness b l) :
    Fintype.card (WitnessOrdering d)=l.factorial := by
  classical
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe,Finset.card_erase_of_mem d.2.prop,d.1.prop]
  simp [Nat.descFactorial_self]


noncomputable def slotSets {N l:ℕ} (I Ic:Finset (Fin N)) (i:Option (Fin l)) :=
  i.elim Ic (fun _=>I)

theorem embedding_ordering_occurrence {N b l:ℕ} (I Ic:Finset (Fin N))
    (Y:Sample N b) (f:Option (Fin l) ↪ Fin b) :
    indicator (∀ i,Y (f i)∈slotSets I Ic i) =
      markedOccurrence I Ic Y (injectionSlots f) (f none) := by
  classical
  unfold markedOccurrence
  congr 1
  apply propext
  constructor
  · intro h
    refine ⟨h none,?_⟩
    intro q hq
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp (Finset.mem_erase.mp hq).2
    cases j with
    | none => exact ((Finset.mem_erase.mp hq).1 hj.symm).elim
    | some j => rw [←hj]; exact h (some j)
  · rintro ⟨hm,h⟩ i
    cases i with
    | none => exact hm
    | some i =>
      exact h _ (Finset.mem_erase.mpr ⟨fun he=>Option.some_ne_none _ (f.injective he),
        Finset.mem_map.mpr ⟨some i,Finset.mem_univ _,rfl⟩⟩)

theorem sum_ordered_occurrences {N b l:ℕ} (I Ic:Finset (Fin N)) (Y:Sample N b) :
    (∑ f:Option (Fin l) ↪ Fin b,indicator (∀ i,Y (f i)∈slotSets I Ic i)) =
      (l.factorial:ℝ)*Zrow (l+1) I Ic Y := by
  classical
  let F (p:Σ d:DistWitness b l,WitnessOrdering d) :=
    markedOccurrence I Ic Y p.1.1.val p.1.2.val
  rw [Fintype.sum_equiv (embeddingOrderingEquiv b l)
    (fun f=>indicator (∀i,Y (f i)∈slotSets I Ic i)) F
    (fun f=>embedding_ordering_occurrence I Ic Y f)] -- orient below
  rw [Fintype.sum_sigma]
  simp only [F,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,witnessOrdering_card]
  rw [←Finset.mul_sum]
  congr 1
  unfold Zrow
  rw [Fintype.sum_sigma]
  have hs : ∑ D : {D:Finset (Fin b) // D.card=l+1},
      ∑ i:↥D.val,markedOccurrence I Ic Y D.val i.val =
      ∑ D∈witnessSets b (l+1),∑ i∈D,markedOccurrence I Ic Y D i := by
    classical
    conv_rhs => rw [←Finset.sum_attach]
    apply Finset.sum_bij (fun D _=>⟨D.val,witnessSets_mem.mpr D.prop⟩)
    · intro D _; simp
    · intro D _ D' _ h; exact Subtype.ext (congrArg (fun E : ↥(witnessSets b (l+1))=>E.val) h)
    · intro D _; exact ⟨⟨D.val,witnessSets_mem.mp D.prop⟩,Finset.mem_univ _,rfl⟩
    · intro D _
      rw [Finset.univ_eq_attach,Finset.sum_attach]
  exact hs


theorem average_average_comm {U V:Type*} [Fintype U] [Fintype V] (F:U→V→ℝ) :
    average (fun u=>average (F u))=average (fun v=>average (fun u=>F u v)) := by
  unfold average
  simp only [←Finset.sum_div,div_div]
  rw [Finset.sum_comm,mul_comm (Fintype.card V:ℝ) (Fintype.card U:ℝ)]

theorem ordered_average_pair {N b l:ℕ} (hk:l+1≤b)
    (I Ic J Jc:Finset (Fin N)) :
    average (fun f:Option (Fin l) ↪ Fin b => average (fun g:Option (Fin l) ↪ Fin b=>
      average (fun Y:Sample N b=>indicator ((∀i,Y (f i)∈slotSets I Ic i) ∧
        ∀j,Y (g j)∈slotSets J Jc j)))) =
      average (fun Y:Sample N b=>Zrow (l+1) I Ic Y*Zrow (l+1) J Jc Y) /
        ((l+1:ℕ)*(b.choose (l+1)):ℝ)^2 := by
  classical
  rw [average_average_comm]
  have hcomm (g:Option (Fin l) ↪ Fin b) :
      average (fun f:Option (Fin l) ↪ Fin b=>average (fun Y:Sample N b=>
      indicator ((∀i,Y (f i)∈slotSets I Ic i) ∧ ∀j,Y (g j)∈slotSets J Jc j)))=
      average (fun Y:Sample N b=>average (fun f:Option (Fin l) ↪ Fin b=>
      indicator ((∀i,Y (f i)∈slotSets I Ic i) ∧ ∀j,Y (g j)∈slotSets J Jc j))) :=
    average_average_comm _
  simp_rw [hcomm]
  rw [average_average_comm]
  have hc : (Fintype.card (Option (Fin l) ↪ Fin b):ℝ) =
      (l.factorial:ℝ)*((l+1:ℕ)*(b.choose (l+1)):ℝ) := by
    rw [Fintype.card_embedding_eq,Fintype.card_option,Fintype.card_fin,Fintype.card_fin]
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.factorial_succ]
    push_cast
    ring
  have hpositive : 0 < ((l+1:ℕ)*(b.choose (l+1)):ℝ) := by
    have h := Nat.choose_pos hk
    positivity
  have hY (Y:Sample N b) :
      average (fun g:Option (Fin l) ↪ Fin b => average (fun f:Option (Fin l) ↪ Fin b=>
      indicator ((∀i,Y (f i)∈slotSets I Ic i) ∧ ∀j,Y (g j)∈slotSets J Jc j))) =
      Zrow (l+1) I Ic Y*Zrow (l+1) J Jc Y / (((l+1:ℕ)*(b.choose (l+1)):ℝ)^2) := by
    unfold average
    simp_rw [←indicator_mul]
    simp_rw [←Finset.sum_mul]
    rw [←Finset.sum_div,←Finset.mul_sum]
    rw [sum_ordered_occurrences I Ic Y,sum_ordered_occurrences J Jc Y,hc]
    field_simp
  simp_rw [hY]
  unfold average
  rw [←Finset.sum_div]
  ring

end SharpSparseBases.WeightedMarked
