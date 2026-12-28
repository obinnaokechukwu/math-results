module

public import DoubleCritical.DiffuseHistory
public import DoubleCritical.DiffuseLocalName
public import DoubleCritical.SampleAvoidanceBridge
public import Mathlib.Data.Finset.Option

@[expose] public section
namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.FiniteExposure
open scoped BigOperators Classical

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h)
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable (hd : 1≤d)

abbrev DV := Vertices (Block E m) d
abbrev DP := Phases (Block E m) d

/-- All actual independent phase coordinates in one block. -/
abbrev DiffuseBlockSample (b : Block E m) :=
  ∀ π : (DP (E:=E) (m:=m) (d:=d)), Equiv.Perm (ordinarySet A π b)

omit [Field E] in
/-- Canonical enumeration of all phase permutations at one block. -/
noncomputable abbrev diffuseBlockFintype (b : Block E m) :
    Fintype (DiffuseBlockSample A b) := by
  classical
  exact @Pi.instFintype (DP (E:=E) (m:=m) (d:=d))
        (fun π => Equiv.Perm (ordinarySet A π b))
        inferInstance inferInstance
        (fun π => @Equiv.instFintype (ordinarySet A π b) (ordinarySet A π b)
          inferInstance inferInstance (Finset.fintypeCoeSort _) (Finset.fintypeCoeSort _))

variable (e : Fin 200 ↪ (DV (E:=E) (m:=m) (d:=d)))

/-- Eagerly define a whole ℕ-indexed family for SequentialExposure.
Only the first 200 coordinates ever enter the count. -/
noncomputable def diffuseΩ (n : ℕ) : Type u := by
  classical
  exact if hn : n<200 then DiffuseBlockSample A (e ⟨n,hn⟩).1 else PUnit

noncomputable instance diffuseΩ_fintype (n : ℕ) :
    Fintype (diffuseΩ A e n) := by
  classical
  unfold diffuseΩ
  split
  · exact diffuseBlockFintype A _
  · infer_instance

noncomputable def diffuseΩEquiv (i : Fin 200) :
    diffuseΩ A e i.val ≃ DiffuseBlockSample A (e i).1 := by
  classical
  apply Equiv.cast
  unfold diffuseΩ
  rw [dite_eq_left i.isLt]

/-- All names already revealed in a given phase. An earlier special
vertex contributes the empty Option.toFinset. -/
noncomputable def diffusePriorNames (σ : GroupSamples E m d)
    (n : ℕ) (hn : n≤200) (hist : History (diffuseΩ A e) n)
    (π : (DP (E:=E) (m:=m) (d:=d))) : Finset (BinName (3^(d-1))) := by
  classical
  let t := historyTupleEquiv (diffuseΩ A e) n hist
  exact (Finset.univ : Finset (Fin n)).biUnion (fun j =>
    let i : Fin 200 := ⟨j.val,lt_of_lt_of_le j.isLt hn⟩
    (diffuseNameAt A hc hroom hd σ π (e i)
      (diffuseΩEquiv A e i (t j) π)).toFinset)

theorem diffusePriorNames_card_le (σ : GroupSamples E m d)
    (n : ℕ) (hn : n≤200) (hist : History (diffuseΩ A e) n)
    (π : (DP (E:=E) (m:=m) (d:=d))) : (diffusePriorNames A hc hroom hd e σ n hn hist π).card≤n := by
  classical
  unfold diffusePriorNames
  calc
    _ ≤ ∑ j : Fin n, (let i : Fin 200 := ⟨j.val,lt_of_lt_of_le j.isLt hn⟩
        (diffuseNameAt A hc hroom hd σ π (e i)
          (diffuseΩEquiv A e i (historyTupleEquiv (diffuseΩ A e) n hist j) π)).toFinset).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin n, 1 := by
      apply Finset.sum_le_sum
      intro j _
      dsimp only
      rw [Option.card_toFinset]
      cases diffuseNameAt A hc hroom hd σ π
        (e ⟨j.val,lt_of_lt_of_le j.isLt hn⟩)
        (diffuseΩEquiv A e ⟨j.val,lt_of_lt_of_le j.isLt hn⟩
          (historyTupleEquiv (diffuseΩ A e) n hist j) π) <;> simp
    _ = n := by simp

/-- The literal set of valid next block samples; for every prefix use its
actual earlier names separately in each phase. -/
noncomputable def diffuseTest (σ : GroupSamples E m d)
    (n : ℕ) (hist : History (diffuseΩ A e) n) :
    Finset (diffuseΩ A e n) := by
  classical
  by_cases hn : n<200
  · let i : Fin 200 := ⟨n,hn⟩
    exact (atLeast
      (fun π => diffuseLocalMatch A hc hroom hd σ π (e i)
        (diffusePriorNames A hc hroom hd e σ n (le_of_lt hn) hist π))
      (requiredPhaseCount n)).map (diffuseΩEquiv A e i).symm.toEmbedding
  · exact ∅

theorem diffuseTest_ratio (σ : GroupSamples E m d)
    (n : ℕ) (hist : History (diffuseΩ A e) n) :
    (diffuseTest A hc hroom hd e σ n hist).card *
      (2*3^(d-1))^(requiredPhaseCount n) ≤
        Fintype.card (diffuseΩ A e n) *
          (200*Fintype.card (DP (E:=E) (m:=m) (d:=d)))^(requiredPhaseCount n) := by
  classical
  unfold diffuseTest
  split_ifs with hn
  · let i : Fin 200 := ⟨n,hn⟩
    let T (π : (DP (E:=E) (m:=m) (d:=d))) := diffuseLocalMatch A hc hroom hd σ π (e i)
      (diffusePriorNames A hc hroom hd e σ n (le_of_lt hn) hist π)
    have hT (π : (DP (E:=E) (m:=m) (d:=d))) := diffuseLocalMatch_ratio A hc hroom hd σ π (e i)
      (diffusePriorNames A hc hroom hd e σ n (le_of_lt hn) hist π)
      200 ((diffusePriorNames_card_le A hc hroom hd e σ n (le_of_lt hn) hist π).trans (le_of_lt hn))
    have h := atLeast_ratio T (requiredPhaseCount n) (2*3^(d-1)) 200 hT
    let _ : Fintype (DiffuseBlockSample A (e i).1) := diffuseBlockFintype A (e i).1
    rw [Finset.card_map,Fintype.card_congr (diffuseΩEquiv A e i)]
    have hR : (Fintype.card (DP (E:=E) (m:=m) (d:=d)))^(requiredPhaseCount n) *
        Fintype.card (DiffuseBlockSample A (e i).1) * 200^(requiredPhaseCount n) =
        Fintype.card (DiffuseBlockSample A (e i).1) *
          (200*Fintype.card (DP (E:=E) (m:=m) (d:=d)))^(requiredPhaseCount n) := by
      rw [mul_pow]
      ac_rfl
    exact h.trans_eq hR
  · simp

/-- Actual history restriction of an actual whole local sample; no random
permutations are introduced here. -/
noncomputable def diffuseActualHistory (θ : LocalSamples A) :
    (n : ℕ) → History (diffuseΩ A e) n
  | 0 => PUnit.unit
  | n+1 =>
    (diffuseActualHistory θ n,by
      classical
      by_cases hn : n<200
      · let i : Fin 200 := ⟨n,hn⟩
        exact (diffuseΩEquiv A e i).symm (fun π => θ π (e i).1)
      · unfold diffuseΩ
        rw [dite_eq_right hn]
        exact PUnit.unit)

omit [Field E] [Fintype E] in
theorem diffuseActualHistory_coordinate (θ : LocalSamples A)
    (n : ℕ) (hn : n≤200) (j : Fin n) :
    let i : Fin 200 := ⟨j.val,lt_of_lt_of_le j.isLt hn⟩
    diffuseΩEquiv A e i
      (historyTupleEquiv (diffuseΩ A e) n
        (diffuseActualHistory A e θ n) j) =
      (fun π => θ π (e i).1) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    classical
    refine Fin.lastCases ?_ (fun k => ?_) j
    · have hlt : n<200 := by omega
      simp only [diffuseActualHistory,historyTupleEquiv,dite_eq_left hlt]
      change diffuseΩEquiv A e ⟨n,hlt⟩
        (@Fin.snoc n (fun i : Fin (n+1) => diffuseΩ A e i.val)
          (historyTupleEquiv (diffuseΩ A e) n
          (diffuseActualHistory A e θ n))
          ((diffuseΩEquiv A e ⟨n,hlt⟩).symm (fun π => θ π (e ⟨n,hlt⟩).1))
          (Fin.last n)) = _
      rw [Fin.snoc_last,Equiv.apply_symm_apply]
      rfl
    · have hn' : n≤200 := by omega
      have hlt : n<200 := by omega
      simp only [diffuseActualHistory,historyTupleEquiv,dite_eq_left hlt]
      change diffuseΩEquiv A e ⟨k.val,lt_of_lt_of_le k.isLt hn'⟩
        (@Fin.snoc n (fun i : Fin (n+1) => diffuseΩ A e i.val)
          (historyTupleEquiv (diffuseΩ A e) n
          (diffuseActualHistory A e θ n))
          ((diffuseΩEquiv A e ⟨n,hlt⟩).symm (fun π => θ π (e ⟨n,hlt⟩).1))
          k.castSucc) = _
      rw [Fin.snoc_castSucc]
      exact ih hn' k

/-- Earlier-name membership is exactly a name observed in the actual
previous block tuple, not a name chosen after conditioning on success. -/
theorem diffusePriorNames_actual_mem (ω : PhaseSamples A) (n : ℕ) (hn : n≤200)
    (π : (DP (E:=E) (m:=m) (d:=d))) (b : BinName (3^(d-1))) :
    b∈diffusePriorNames A hc hroom hd e ω.1 n hn
      (diffuseActualHistory A e ω.2.1 n) π ↔
      ∃ j : Fin n,
        diffuseNameAt A hc hroom hd ω.1 π
          (e ⟨j.val,lt_of_lt_of_le j.isLt hn⟩)
          (ω.2.1 π (e ⟨j.val,lt_of_lt_of_le j.isLt hn⟩).1)=some b := by
  classical
  unfold diffusePriorNames
  constructor
  · intro hb
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hb
    refine ⟨j,?_⟩
    have he := congrFun (diffuseActualHistory_coordinate A e ω.2.1 n hn j) π
    dsimp only at hj
    rw [he,Option.mem_toFinset] at hj
    cases hname : diffuseNameAt A hc hroom hd ω.1 π
      (e ⟨j.val,lt_of_lt_of_le j.isLt hn⟩)
      (ω.2.1 π (e ⟨j.val,lt_of_lt_of_le j.isLt hn⟩).1) with
    | none => simp [hname] at hj
    | some n =>
      have hn : n=b := by simpa only [hname,Option.mem_some] using hj
      exact congrArg some hn
  · rintro ⟨j,hj⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨j,Finset.mem_univ _,?_⟩
    have he := congrFun (diffuseActualHistory_coordinate A e ω.2.1 n hn j) π
    dsimp only
    rw [he,Option.mem_toFinset,hj]
    exact Option.mem_some_self b

variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

noncomputable abbrev diffuseGraph (ω : PhaseSamples A) := sampleGraph A hc hroom hd G hclique ω

/-- A fixed ordered witness's whole actual local family lies in every
required prefix test. The combinatorial earlier-phase count is proved by
diffuse_required_phases; each of its actual phase matches is in the local
name test using earlier actual sampled vertices. -/
theorem diffuseActualHistory_kept (ω : PhaseSamples A) (S : Finset (DV (E:=E) (m:=m) (d:=d)))
    (he : ∀ i,e i∈S) (hmark : Disjoint S (diffuseGraph A hc hroom hd G hclique ω).marks)
    (hstable : (diffuseGraph A hc hroom hd G hclique ω).Stable S)
    (hcap : ∀ π b,(S∩(diffuseGraph A hc hroom hd G hclique ω).bin π b).card≤31)
    (n : ℕ) (hn : n≤200) :
    diffuseActualHistory A e ω.2.1 n ∈
      keptHistories (diffuseΩ A e) (diffuseTest A hc hroom hd e ω.1) n := by
  classical
  induction n with
  | zero => exact Finset.mem_singleton_self _
  | succ n ih =>
    have hlt : n<200 := by omega
    let i : Fin 200 := ⟨n,hlt⟩
    let hist := diffuseActualHistory A e ω.2.1 n
    let θ : DiffuseBlockSample A (e i).1 := fun π => ω.2.1 π (e i).1
    let U (π : (DP (E:=E) (m:=m) (d:=d))) := diffusePriorNames A hc hroom hd e ω.1 n (le_of_lt hlt) hist π
    let D := diffuseGraph A hc hroom hd G hclique ω
    let pre := D.matchedPriorPhases (PhaseData.orderedPredecessors e i) (e i)
    have hpre := D.diffuse_required_phases S e he hmark hstable hcap i
    have hsub : pre ⊆ (Finset.univ : Finset (DP (E:=E) (m:=m) (d:=d))).filter
      (fun π => θ π∈diffuseLocalMatch A hc hroom hd ω.1 π (e i) (U π)) := by
      intro π hp
      simp only [pre,PhaseData.matchedPriorPhases,Finset.mem_filter] at hp
      obtain ⟨x,hx⟩ := hp.2
      simp only [PhaseData.priorPhaseMatches,Finset.mem_filter] at hx
      obtain ⟨b,hib,hxb⟩ := hx.2
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hx.1
      have hjname := (diffuseNameAt_bin A hc hroom hd G hclique ω π _ b).mpr hxb
      have hin : b∈U π := (diffusePriorNames_actual_mem A hc hroom hd e ω n
        (le_of_lt hlt) π b).mpr ⟨j,hjname⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,hin,
          (diffuseNameAt_bin A hc hroom hd G hclique ω π _ b).mpr hib⟩⟩
    let _ : Fintype (DiffuseBlockSample A (e i).1) := diffuseBlockFintype A (e i).1
    have htest : θ∈atLeast
      (fun π => diffuseLocalMatch A hc hroom hd ω.1 π (e i) (U π))
      (requiredPhaseCount n) := by
      have hcnt : requiredPhaseCount n ≤ ((Finset.univ : Finset (DP (E:=E) (m:=m) (d:=d))).filter
        (fun π => θ π∈diffuseLocalMatch A hc hroom hd ω.1 π (e i) (U π))).card :=
        hpre.trans (Finset.card_le_card hsub)
      simp only [atLeast,Finset.mem_filter,Finset.mem_univ,true_and]
      apply hcnt.trans_eq
      apply congrArg Finset.card
      ext π
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    have hmem : (diffuseΩEquiv A e i).symm θ ∈
      diffuseTest A hc hroom hd e ω.1 n hist := by
      unfold diffuseTest
      simp only [dite_eq_left hlt]
      exact Finset.mem_map.mpr ⟨θ,htest,rfl⟩
    unfold diffuseActualHistory
    change (hist,_) ∈ extendHistories _ _
    apply Finset.mem_biUnion.mpr
    refine ⟨hist,ih (by omega),?_⟩
    simp only [dite_eq_left hlt]
    exact Finset.mem_image.mpr ⟨_,hmem,rfl⟩

/-- Exact full-local-coordinate equivalence: swap phase/block, split selected
blocks from remaining, transport selected indices to Ω, and nest History. -/
noncomputable def diffuseLocalHistoryEquiv
    (hblock : Function.Injective (fun i => (e i).1)) :
    LocalSamples A ≃ (History (diffuseΩ A e) 200 ×
      (∀ b : {b : Block E m // b∉Set.range (fun i : Fin 200 => (e i).1)},
        DiffuseBlockSample A b.val)) := by
  classical
  let eb : Fin 200 ↪ Block E m := ⟨fun i => (e i).1,hblock⟩
  let swap : LocalSamples A ≃ (∀ b : Block E m,DiffuseBlockSample A b) :=
    {toFun := fun θ b π=>θ π b
     invFun := fun g π b=>g b π
     left_inv := fun θ=>rfl
     right_inv := fun g=>rfl}
  let selected : (∀ i : Fin 200,DiffuseBlockSample A (e i).1) ≃
      History (diffuseΩ A e) 200 :=
    (Equiv.piCongrRight (fun i => (diffuseΩEquiv A e i).symm)).trans
      (historyTupleEquiv (diffuseΩ A e) 200).symm
  exact (swap.trans (splitSelectedPi eb (DiffuseBlockSample A))).trans
    (Equiv.prodCongr selected (Equiv.refl _))

omit [Field E] [Fintype E] in
theorem diffuseLocalHistoryEquiv_fst (hblock : Function.Injective (fun i => (e i).1))
    (θ : LocalSamples A) :
    (diffuseLocalHistoryEquiv A e hblock θ).1=diffuseActualHistory A e θ 200 := by
  classical
  apply (historyTupleEquiv (diffuseΩ A e) 200).injective
  funext i
  apply (diffuseΩEquiv A e i).injective
  rw [diffuseActualHistory_coordinate A e θ 200 (le_refl 200) i]
  simp [diffuseLocalHistoryEquiv, splitSelectedPi,
    Equiv.piCongrRight_apply, Equiv.apply_symm_apply]
  change (Equiv.piCongrLeft
    (fun b : Set.range (fun j : Fin 200 => (e j).1) => DiffuseBlockSample A b.val)
    (Equiv.ofInjective (fun j : Fin 200 => (e j).1) hblock)).symm
      (fun b π => θ π b.val) i = _
  rw [Equiv.piCongrLeft_symm_apply]
  rfl

/-- Equality transport of the same complete full-local equivalence to an
abstract history length. The equality to 200 is literal, not a new sampling
condition or an ignored-coordinate assumption. -/
noncomputable def diffuseLocalHistoryEquivAt
    (hblock : Function.Injective (fun i => (e i).1))
    (N : ℕ) (hN : N=200) :
    LocalSamples A ≃ (History (diffuseΩ A e) N ×
      (∀ b : {b : Block E m // b∉Set.range (fun i : Fin 200 => (e i).1)},
        DiffuseBlockSample A b.val)) :=
  Eq.ndrec (motive := fun k => LocalSamples A ≃ (History (diffuseΩ A e) k ×
      (∀ b : {b : Block E m // b∉Set.range (fun i : Fin 200 => (e i).1)},
        DiffuseBlockSample A b.val)))
    (diffuseLocalHistoryEquiv A e hblock) hN.symm

omit [Field E] [Fintype E] in
theorem diffuseLocalHistoryEquivAt_fst
    (hblock : Function.Injective (fun i => (e i).1))
    (N : ℕ) (hN : N=200) (θ : LocalSamples A) :
    (diffuseLocalHistoryEquivAt A e hblock N hN θ).1 =
      diffuseActualHistory A e θ N := by
  subst N
  change (diffuseLocalHistoryEquiv A e hblock θ).1 =
    diffuseActualHistory A e θ 200
  rw [diffuseLocalHistoryEquiv_fst]

/-- A fixed tuple event in the actual full sample; requiring injectivity
here introduces no restriction on BadDiffuse200 witnesses. -/
def diffuseFixedTuple (ω : PhaseSamples A) (t : Fin 200 → (DV (E:=E) (m:=m) (d:=d))) : Prop :=
  let D := diffuseGraph A hc hroom hd G hclique ω
  Function.Injective t ∧ ∃ S : Finset (DV (E:=E) (m:=m) (d:=d)),S.card=200 ∧ (∀ i,t i∈S) ∧
    Disjoint S D.marks ∧ D.Stable S ∧ ∀ π b,(S∩D.bin π b).card≤31

/-- Every actual witness for a fixed tuple has distinct blocks. -/
theorem diffuseFixedTuple_blocks (ω : PhaseSamples A) (t : Fin 200 → (DV (E:=E) (m:=m) (d:=d)))
    (ht : diffuseFixedTuple A hc hroom hd G hclique ω t) :
    Function.Injective (fun i => (t i).1) := by
  classical
  let D := diffuseGraph A hc hroom hd G hclique ω
  obtain ⟨hinj,S,_,he,hmark,hstable,_⟩ := ht
  intro i j hij
  by_contra hn
  have hnm : t i∉D.marks := fun hx => Finset.disjoint_left.mp hmark (he i) hx
  exact D.stable_pair_different_blocks S hstable (he i) (he j) hnm
    (fun h=>hn (hinj h)) hij

/-- Convert the same fixed-tuple witness to its actual kept history at a
symbolic length, avoiding expansion of a 200-fold dependent product. -/
theorem diffuseFixedTuple_kept_history (ω : PhaseSamples A)
    (ht : diffuseFixedTuple A hc hroom hd G hclique ω e)
    (n : ℕ) (hn : n≤200) :
    diffuseActualHistory A e ω.2.1 n ∈
      keptHistories (diffuseΩ A e) (diffuseTest A hc hroom hd e ω.1) n := by
  obtain ⟨_,S,_,he,hm,hs,hcap⟩ := ht
  exact diffuseActualHistory_kept A hc hroom hd e G hclique ω S he hm hs hcap n hn

/-- Symbolic exponent and abstract length, retaining the exact full sample. -/
theorem diffuseFixedLocal_ratio_atPower (N : ℕ) (hN : N=200)
    (power : ℕ) (hpower : power≤640) (σ : GroupSamples E m d)
    (τ : TypeSamples E m) (t : Fin 200 → (DV (E:=E) (m:=m) (d:=d)))
    (hnum : 200*Fintype.card (DP (E:=E) (m:=m) (d:=d))≤2*3^(d-1)) :
    let _ : Fintype (LocalSamples A) :=
      @Pi.instFintype (Phases (Block E m) d)
        (fun π => ∀ b : Block E m, Equiv.Perm (ordinarySet A π b))
        inferInstance inferInstance
        (fun π => @Pi.instFintype (Block E m) (fun b => Equiv.Perm (ordinarySet A π b))
          inferInstance inferInstance
          (fun b => @Equiv.instFintype (ordinarySet A π b) (ordinarySet A π b)
            inferInstance inferInstance (Finset.fintypeCoeSort _) (Finset.fintypeCoeSort _)))
    ((Finset.univ : Finset (LocalSamples A)).filter (fun θ =>
      diffuseFixedTuple A hc hroom hd G hclique (σ,θ,τ) t)).card *
        (2*3^(d-1))^power ≤ Fintype.card (LocalSamples A) *
          (200*Fintype.card (DP (E:=E) (m:=m) (d:=d)))^power := by
  classical
  let _ : Fintype (LocalSamples A) :=
    @Pi.instFintype (Phases (Block E m) d)
      (fun π => ∀ b : Block E m, Equiv.Perm (ordinarySet A π b))
      inferInstance inferInstance
      (fun π => @Pi.instFintype (Block E m) (fun b => Equiv.Perm (ordinarySet A π b))
        inferInstance inferInstance
        (fun b => @Equiv.instFintype (ordinarySet A π b) (ordinarySet A π b)
        inferInstance inferInstance (Finset.fintypeCoeSort _) (Finset.fintypeCoeSort _)))
  let F := (Finset.univ : Finset (LocalSamples A)).filter (fun θ =>
      diffuseFixedTuple A hc hroom hd G hclique (σ,θ,τ) t)
  by_cases hb : Function.Injective (fun i => (t i).1)
  · have ht : Function.Injective t := fun _ _ he=>hb (congrArg Prod.fst he)
    let e : Fin 200 ↪ (DV (E:=E) (m:=m) (d:=d)) := ⟨t,ht⟩
    let test := diffuseTest A hc hroom hd e σ
    let K := keptHistories (diffuseΩ A e) test N
    let d0 := 2*3^(d-1)
    let u0 := 200*Fintype.card (DP (E:=E) (m:=m) (d:=d))
    let L := ∑ i∈Finset.range N,requiredPhaseCount i
    have hseq := sequential_exposure test
      (fun i=>d0^(requiredPhaseCount i)) (fun i=>u0^(requiredPhaseCount i))
      (fun n hist _=>diffuseTest_ratio A hc hroom hd e σ n hist) N
    rw [Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum] at hseq
    have hK : K.card*d0^L≤Fintype.card (History (diffuseΩ A e) N)*u0^L := hseq
    let R := {b : Block E m // b∉Set.range (fun i : Fin 200 => (e i).1)}
    let _ : Fintype (∀ b : R, DiffuseBlockSample A b.val) :=
      @Pi.instFintype R (fun b => DiffuseBlockSample A b.val)
        inferInstance inferInstance (fun b => diffuseBlockFintype A b.val)
    have kept : ∀ θ ∈ F, (diffuseLocalHistoryEquivAt A e hb N hN θ).1 ∈ K := by
      intro θ hθ
      have hθ' : diffuseFixedTuple A hc hroom hd G hclique (σ,θ,τ) t :=
        (Finset.mem_filter.mp hθ).2
      rw [diffuseLocalHistoryEquivAt_fst]
      exact diffuseFixedTuple_kept_history A hc hroom hd e G hclique (σ,θ,τ)
        hθ' N hN.le
    have hFull := @product_event_ratio (LocalSamples A) (History (diffuseΩ A e) N)
      (∀ b : R, DiffuseBlockSample A b.val)
      inferInstance (historyFintype (diffuseΩ A e) N) inferInstance
      (diffuseLocalHistoryEquivAt A e hb N hN) F K (d0^L) (u0^L) kept hK
    have weaken (k : ℕ) (hk : k≤L) :
        F.card*d0^k ≤ Fintype.card (LocalSamples A)*u0^k :=
      weaken_power_ratio F.card (Fintype.card (LocalSamples A)) d0 u0 k L
        (by dsimp [d0]; positivity) hnum hk hFull
    have hL : 640≤L := by
      dsimp only [L]
      rw [hN]
      exact recognition_required_sum
    exact weaken power (hpower.trans hL)
  · have hF : F=∅ := by
      ext θ
      constructor
      · intro hθ
        exact False.elim (hb (diffuseFixedTuple_blocks A hc hroom hd G hclique _
          t (Finset.mem_filter.mp hθ).2))
      · intro hθ
        exact False.elim (Finset.notMem_empty _ hθ)
    change F.card*_≤_
    rw [hF]
    simp

/-- The same local count at an abstract history length equal to 200 keeps
all elaboration over History symbolic. -/
theorem diffuseFixedLocal_ratio_at (N : ℕ) (hN : N=200) (σ : GroupSamples E m d)
    (τ : TypeSamples E m) (t : Fin 200 → (DV (E:=E) (m:=m) (d:=d)))
    (hnum : 200*Fintype.card (DP (E:=E) (m:=m) (d:=d))≤2*3^(d-1)) :
    let _ : Fintype (LocalSamples A) :=
      @Pi.instFintype (Phases (Block E m) d)
        (fun π => ∀ b : Block E m, Equiv.Perm (ordinarySet A π b))
        inferInstance inferInstance
        (fun π => @Pi.instFintype (Block E m) (fun b => Equiv.Perm (ordinarySet A π b))
          inferInstance inferInstance
          (fun b => @Equiv.instFintype (ordinarySet A π b) (ordinarySet A π b)
            inferInstance inferInstance (Finset.fintypeCoeSort _) (Finset.fintypeCoeSort _)))
    ((Finset.univ : Finset (LocalSamples A)).filter (fun θ =>
      diffuseFixedTuple A hc hroom hd G hclique (σ,θ,τ) t)).card *
        (2*3^(d-1))^640 ≤ Fintype.card (LocalSamples A) *
          (200*Fintype.card (DP (E:=E) (m:=m) (d:=d)))^640 :=
  diffuseFixedLocal_ratio_atPower A hc hroom hd G hclique N hN 640 (le_refl 640) σ τ t hnum

/-- For each frozen σ and τ, exact count over every actual local family. -/
theorem diffuseFixedLocal_ratio (σ : GroupSamples E m d)
    (τ : TypeSamples E m) (t : Fin 200 → (DV (E:=E) (m:=m) (d:=d)))
    (hnum : 200*Fintype.card (DP (E:=E) (m:=m) (d:=d))≤2*3^(d-1)) :
    let _ : Fintype (LocalSamples A) :=
      @Pi.instFintype (Phases (Block E m) d)
        (fun π => ∀ b : Block E m, Equiv.Perm (ordinarySet A π b))
        inferInstance inferInstance
        (fun π => @Pi.instFintype (Block E m) (fun b => Equiv.Perm (ordinarySet A π b))
          inferInstance inferInstance
          (fun b => @Equiv.instFintype (ordinarySet A π b) (ordinarySet A π b)
            inferInstance inferInstance (Finset.fintypeCoeSort _) (Finset.fintypeCoeSort _)))
    ((Finset.univ : Finset (LocalSamples A)).filter (fun θ =>
      diffuseFixedTuple A hc hroom hd G hclique (σ,θ,τ) t)).card *
        (2*3^(d-1))^640 ≤ Fintype.card (LocalSamples A) *
          (200*Fintype.card (DP (E:=E) (m:=m) (d:=d)))^640 :=
  diffuseFixedLocal_ratio_at A hc hroom hd G hclique 200 rfl σ τ t hnum

/-- Rearrange the *actual* Cartesian sample, keeping all group and bit
coordinates as the first component. -/
def diffuseFreezeEquiv :
    PhaseSamples A ≃ (GroupSamples E m d × TypeSamples E m) × LocalSamples A where
  toFun ω := ((ω.1,ω.2.2),ω.2.1)
  invFun x := (x.1.1,x.2,x.1.2)
  left_inv x := by rcases x with ⟨_,_,_⟩; rfl
  right_inv x := by rcases x with ⟨⟨_,_⟩,_⟩; rfl

/-- Count a finite event via a full product equivalence and every frozen slice. -/
theorem diffuseFrozenProduct_ratio {Ω X Y : Type*}
    [Fintype Ω] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (e : Ω ≃ X × Y) (F : Finset Ω) (next : X → Finset Y) (den num : ℕ)
    (hmem : ∀ ω ∈ F, (e ω).2 ∈ next (e ω).1)
    (hcount : ∀ z ∈ (Finset.univ : Finset X),
      (next z).card * den ≤ Fintype.card Y * num) :
    F.card * den ≤ Fintype.card Ω * num := by
  have hsub : F.map e.toEmbedding ⊆ extendHistories Finset.univ next := by
    intro x hx
    obtain ⟨ω,hω,rfl⟩ := Finset.mem_map.mp hx
    apply Finset.mem_biUnion.mpr
    refine ⟨(e ω).1,Finset.mem_univ _,?_⟩
    exact Finset.mem_image.mpr ⟨(e ω).2,hmem ω hω,rfl⟩
  calc
    F.card*den = (F.map e.toEmbedding).card*den := by rw [Finset.card_map]
    _ ≤ (extendHistories Finset.univ next).card*den :=
      Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ _ := extend_history_count Finset.univ next den num hcount
    _ = _ := by rw [Finset.card_univ,Fintype.card_congr e,Fintype.card_prod]

theorem diffuseFixedFull_ratio (t : Fin 200 → (DV (E:=E) (m:=m) (d:=d)))
    (hnum : 200*Fintype.card (DP (E:=E) (m:=m) (d:=d))≤2*3^(d-1)) :
    ((Finset.univ : Finset (PhaseSamples A)).filter (fun ω =>
      diffuseFixedTuple A hc hroom hd G hclique ω t)).card *
        (2*3^(d-1))^640 ≤ Fintype.card (PhaseSamples A) *
          (200*Fintype.card (DP (E:=E) (m:=m) (d:=d)))^640 := by
  classical
  let _ : Fintype (LocalSamples A) :=
    @Pi.instFintype (Phases (Block E m) d)
      (fun π => ∀ b : Block E m, Equiv.Perm (ordinarySet A π b))
      inferInstance inferInstance
      (fun π => @Pi.instFintype (Block E m) (fun b => Equiv.Perm (ordinarySet A π b))
        inferInstance inferInstance
        (fun b => @Equiv.instFintype (ordinarySet A π b) (ordinarySet A π b)
        inferInstance inferInstance (Finset.fintypeCoeSort _) (Finset.fintypeCoeSort _)))
  let fg : Fintype (GroupSamples E m d) :=
    @Pi.instFintype (Phases (Block E m) d)
      (fun _ => Fin m → Equiv.Perm (BinName (3^(d-1)))) inferInstance inferInstance
      (fun _ => @Pi.instFintype (Fin m) (fun _ => Equiv.Perm (BinName (3^(d-1))))
        inferInstance inferInstance
        (fun _ => @Equiv.instFintype (BinName (3^(d-1))) (BinName (3^(d-1)))
          inferInstance inferInstance inferInstance inferInstance))
  let ft : Fintype (TypeSamples E m) :=
    @Pi.instFintype (Block E m) (fun _ => Bool) inferInstance inferInstance
      (fun _ => inferInstance)
  let _ : Fintype (GroupSamples E m d × TypeSamples E m) :=
    @instFintypeProd (GroupSamples E m d) (TypeSamples E m) fg ft
  let F := (Finset.univ : Finset (PhaseSamples A)).filter (fun ω =>
      diffuseFixedTuple A hc hroom hd G hclique ω t)
  let next (z : GroupSamples E m d × TypeSamples E m) :=
    (Finset.univ : Finset (LocalSamples A)).filter (fun θ =>
      diffuseFixedTuple A hc hroom hd G hclique (z.1,θ,z.2) t)
  have hmem : ∀ ω ∈ F, (diffuseFreezeEquiv A ω).2 ∈ next (diffuseFreezeEquiv A ω).1 := by
    intro ω hω
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hω).2⟩
  exact diffuseFrozenProduct_ratio (diffuseFreezeEquiv A) F next _ _ hmem
    (fun z _ => diffuseFixedLocal_ratio A hc hroom hd G hclique z.1 z.2 t hnum)

/-- Actual global badSet2 bound, over all n^200 tuple functions. -/
theorem actual_bad_diffuse200_raw (hnum : 200*Fintype.card (DP (E:=E) (m:=m) (d:=d))≤2*3^(d-1)) :
    (badSets hc hroom A hd G hclique 2).card*(2*3^(d-1))^640 ≤
      Fintype.card (PhaseSamples A)*(Fintype.card (DV (E:=E) (m:=m) (d:=d)))^200*
        (200*Fintype.card (DP (E:=E) (m:=m) (d:=d)))^640 := by
  classical
  let events (t : Fin 200 → (DV (E:=E) (m:=m) (d:=d))) :=
    (Finset.univ : Finset (PhaseSamples A)).filter (fun ω =>
      diffuseFixedTuple A hc hroom hd G hclique ω t)
  have hsub : badSets hc hroom A hd G hclique 2 ⊆
      (Finset.univ : Finset (Fin 200 → (DV (E:=E) (m:=m) (d:=d)))).biUnion events := by
    intro ω hw
    have hbad : (diffuseGraph A hc hroom hd G hclique ω).BadDiffuse200 :=
      (Finset.mem_filter.mp hw).2
    obtain ⟨S,e,hcardS,he,_,hm,hs,hcap⟩ :=
      (diffuseGraph A hc hroom hd G hclique ω).diffuse_ordered hbad
    exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.injective,S,hcardS,he,hm,hs,hcap⟩⟩
  have h := union_ratio (Finset.univ : Finset (Fin 200 → (DV (E:=E) (m:=m) (d:=d)))) events
    ((2*3^(d-1))^640) ((200*Fintype.card (DP (E:=E) (m:=m) (d:=d)))^640)
    (fun t _=>diffuseFixedFull_ratio A hc hroom hd G hclique t hnum)
  calc
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ _ := h
    _ = _ := by
      rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin]
      rw [Nat.mul_comm ((Fintype.card (DV (E:=E) (m:=m) (d:=d)))^200) (Fintype.card (PhaseSamples A))]

end DoubleCritical.SpecialForms
