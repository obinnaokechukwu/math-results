module
public import SharpSparseBases.UnweightedDiagonalPatterns
public import SharpSparseBases.UnweightedInjectionAverage

@[expose] public section
namespace SharpSparseBases
open WeightedMarked
universe u
variable {A X Last : Type u} [DecidableEq A] {d b k : ℕ} {Z : Fin d→Type u}
variable [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] [Fintype Last] [Nonempty Last] [DecidableEq Last]

/-- Conditional second witness count for fixed first witness and fixed second symbol set.
The first witness's success probability N^{-k} is divided out only after integration. -/
theorem diagonal_fixed_sets_bound (T : SolvedTable X A Z Last) (x : X)
    (U V : {S : Finset A // S.card=k}) (hk : 0<k) (hkb:k≤b)
    (f : Fin (d+1)→(↥U.val ↪ Fin b)) (Q : ℝ) (hQ:1≤Q)
    (hsize : ∀ i,1/(Fintype.card (Z i):ℝ)≤Q/(Fintype.card Last:ℝ)) :
    (∑ g : Fin (d+1)→(↥V.val ↪ Fin b),
      uniformProb (fun s => witnessSuccess T x (⟨U,f⟩:UnweightedWitness A d b k) s ∧
        witnessSuccess T x (⟨V,g⟩:UnweightedWitness A d b k) s)) *
      (Fintype.card Last:ℝ)^k ≤
      overlapLoss d b k (Fintype.card Last) Q *
        ∑ J∈(U.val∩V.val).powerset,(((b:ℝ)^(d+1))/(Fintype.card Last:ℝ))^(k-J.card) := by
  classical
  let N := (Fintype.card Last:ℝ)
  let L := Q^2*N^(1/(2*((d+1):ℝ)))
  let ρ := (b:ℝ)^(d+1)/N
  let G := Fin (d+1)→(↥V.val↪Fin b)
  let pat (g : G) := coloredOverlap f g
  let P := (Finset.univ : Finset G).image pat
  let Good (E : Finset (Fin (d+1)×(↥U.val×↥V.val))) := ∀ p∈allFullPairs E,p.1.val=p.2.val
  let F (E : Finset (Fin (d+1)×(↥U.val×↥V.val))) :=
    if Good E then L^(nonFullEdges E).card * N^(allFullPairs E).card/N^k else 0
  let res : Finset (Finset (Fin (d+1)×(↥U.val×↥V.val))) :=
    if d=0 then {∅} else Finset.univ.powerset
  have hN : 0<N := by dsimp [N]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card Last)
  have hb : 0<b := hk.trans_le hkb
  have hL : 0≤L := by dsimp [L]; positivity
  have hρ : 0≤ρ := by dsimp [ρ]; positivity
  have hV : Fintype.card ↥V.val=k := by simp [V.property]
  have hU : Fintype.card ↥U.val=k := by simp [U.property]
  have hF (g:G) :
      uniformProb (fun s => witnessSuccess T x (⟨U,f⟩:UnweightedWitness A d b k) s ∧
        witnessSuccess T x (⟨V,g⟩:UnweightedWitness A d b k) s)*N^k ≤ F (pat g) := by
    have h := (joint_witness_component_bound (⟨U,f⟩:UnweightedWitness A d b k)
      (⟨V,g⟩:UnweightedWitness A d b k) T x x Q hQ hsize).2
    rw [fullPairMatching_eq_allFullPairs,sharedSlots_eq_coloredOverlap_card] at h
    have hcard := pattern_card (pat g)
    have hc : (pat g).card-(d+1)*(allFullPairs (pat g)).card=(nonFullEdges (pat g)).card := by omega
    change _ ≤ L^((pat g).card-(d+1)*(allFullPairs (pat g)).card)*
      ∏ p∈allFullPairs (pat g),N*overlapG T x x p.1.val p.2.val at h
    rw [hc,Nat.mul_comm,pow_mul,pow_two] at h
    unfold F
    by_cases hg : Good (pat g)
    · rw [ite_eq_left hg]
      rw [diagonal_full_weight _ T x hg] at h
      apply (le_div_iff₀ (pow_pos hN _)).mpr
      nlinarith only [h]
    · rw [ite_eq_right hg]
      have hg' : ∃ p∈allFullPairs (pat g),p.1.val≠p.2.val := by
        unfold Good at hg; push Not at hg; exact hg
      rw [diagonal_full_weight_zero _ T x hg',mul_zero] at h
      have hp : 0<N^k := pow_pos hN _
      nlinarith only [h,hp]
  have hsum := Finset.sum_le_sum (fun g (_:g∈(Finset.univ:Finset G))=>hF g)
  rw [←Finset.sum_mul,sum_pattern pat F] at hsum
  apply hsum.trans
  have hF0 (E : Finset (Fin (d+1)×(↥U.val×↥V.val))) :
      0≤F E := by unfold F; split <;> positivity
  have hterm (E : Finset (Fin (d+1)×(↥U.val×↥V.val))) (hE:E∈P) :
      (((Finset.univ : Finset G).filter fun g=>pat g=E).card:ℝ)*F E ≤
      if Good E then ρ^(k-(diagonalLabels (allFullPairs E)).card)*(L/b)^(nonFullEdges E).card else 0 := by
    have hcount := realized_pattern_card_bound hV f E hE
    obtain ⟨g,_,hg⟩ := Finset.mem_image.mp hE
    have hslice (i : Fin (d+1)) : (axisSlice E i).card≤k := hg ▸ realized_pattern_slice_card f g hV i
    have hcard := pattern_card E
    have hEcard : E.card≤(d+1)*k := by
      rw [←axisSlice_card_sum E]
      calc
        _ ≤ ∑ _i : Fin (d+1),k := Finset.sum_le_sum fun i _=>hslice i
        _ = _ := by simp
    have hm : (allFullPairs E).card≤k := by
      have hsub : allFullPairs E⊆axisSlice E (Fin.last d) := by
        intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2 _⟩
      exact (Finset.card_le_card hsub).trans (hslice _)
    have he : (nonFullEdges E).card≤(d+1)*(k-(allFullPairs E).card) := by
      have hh : (d+1)*(k-(allFullPairs E).card)+(d+1)*(allFullPairs E).card=(d+1)*k := by
        rw [←Nat.mul_add,Nat.sub_add_cancel hm]
      omega
    by_cases hG : Good E
    · rw [ite_eq_left hG,diagonalLabels_card _ hG]
      calc
        _ ≤ (b:ℝ)^((d+1)*k-E.card)*F E := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (hF0 E)
        _ = _ := by
          unfold F; rw [ite_eq_left hG,←hcard]
          rw [←mul_div_assoc,←mul_assoc,diagonal_pattern_scalar b (d+1) k _ _ hm he hb N L hN]
    · simp [F,hG]
  apply (Finset.sum_le_sum hterm).trans
  let pg := P.filter Good
  rw [←Finset.sum_filter]
  have hmaps : ∀ E∈pg,(diagonalLabels (allFullPairs E),nonFullEdges E)∈(U.val∩V.val).powerset ×ˢ res := by
    intro E hE
    have hg := (Finset.mem_filter.mp hE).2
    refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (diagonalLabels_subset _ hg),?_⟩
    by_cases hd:d=0
    · subst d; simp [res,nonFullEdges_one]
    · simp [res,hd]
  have hbound : (∑ E∈pg,ρ^(k-(diagonalLabels (allFullPairs E)).card)*(L/b)^(nonFullEdges E).card) ≤
      ∑ p∈(U.val∩V.val).powerset ×ˢ res,ρ^(k-p.1.card)*(L/b)^p.2.card := by
    apply Finset.sum_le_sum_of_injOn (fun E => (diagonalLabels (allFullPairs E),nonFullEdges E))
    · intro E hE E' hE' h
      have he := diagonalLabels_injective (Finset.mem_filter.mp hE).2 (Finset.mem_filter.mp hE').2 (congrArg Prod.fst h)
      have hr : nonFullEdges E=nonFullEdges E' := congrArg Prod.snd h
      rw [←pattern_reconstruct E,←pattern_reconstruct E',he,hr]
    · intro p hp
      obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hp
      exact hmaps E hE
    · intro E _; exact le_rfl
    · intro p _ _; positivity
  apply hbound.trans
  rw [Finset.sum_product]
  have hres : (∑ E∈res,(L/b)^E.card)≤overlapLoss d b k N Q := by
    by_cases hd:d=0
    · simp [res,hd,overlapLoss]
    · simp only [res,hd,ite_false,overlapLoss]
      have hs : (∑ E∈(Finset.univ : Finset (Fin (d+1)×(↥U.val×↥V.val))).powerset,(L/b)^E.card) =
          (1+L/b)^((d+1)*k*k) := by
        rw [show (∑ E∈(Finset.univ : Finset (Fin (d+1)×(↥U.val×↥V.val))).powerset,(L/b)^E.card) =
          ∑ E∈(Finset.univ : Finset (Fin (d+1)×(↥U.val×↥V.val))).powerset,∏ _p∈E,L/b by simp [div_pow]]
        rw [←Finset.prod_one_add]
        simp [Fintype.card_prod,hU,hV,Nat.mul_assoc]
      rw [hs]
      apply pow_le_pow_left₀ (by positivity)
      apply add_le_add_right
      have hB : 0<((b-k+1:ℕ):ℝ) := by positivity
      have hBb : ((b-k+1:ℕ):ℝ)≤b := by exact_mod_cast (show b-k+1≤b by omega)
      exact div_le_div_of_nonneg_left hL hB hBb
  calc
    _ = ∑ J∈(U.val∩V.val).powerset,ρ^(k-J.card)*(∑ E∈res,(L/b)^E.card) := by simp [Finset.mul_sum]
    _ ≤ ∑ J∈(U.val∩V.val).powerset,ρ^(k-J.card)*overlapLoss d b k N Q :=
      Finset.sum_le_sum fun J _=>mul_le_mul_of_nonneg_left hres (pow_nonneg hρ _)
    _ = _ := by rw [←Finset.sum_mul,mul_comm]

end SharpSparseBases
