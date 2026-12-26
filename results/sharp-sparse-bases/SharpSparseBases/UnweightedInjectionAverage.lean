module
public import SharpSparseBases.WitnessPositionAverage

/-! # Actual injection-averaged joint witness success (source matching lemma) -/
@[expose] public section
namespace SharpSparseBases
universe u
variable {X A Last : Type u} {d b k : ℕ} {Z : Fin d→Type u} [DecidableEq A]
  [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] [Fintype Last] [Nonempty Last] [DecidableEq Last]

/-- The source's exact D factor, 1 for one list (no partial edges). -/
noncomputable def overlapLoss (d b k : ℕ) (N Q : ℝ) : ℝ :=
  if d=0 then 1 else (1+Q^2*N^(1/(2*((d+1):ℝ)))/((b-k+1:ℕ):ℝ))^((d+1)*k*k)

theorem fixed_first_injection_mean_bound (T : SolvedTable X A Z Last) (x y : X)
    (U V : {S : Finset A // S.card=k}) (hkb : k≤b)
    (f : Fin (d+1)→({a // a∈U.val} ↪ Fin b)) (Q : ℝ) (hQ : 1≤Q)
    (hsize : ∀ i,1/(Fintype.card (Z i):ℝ)≤Q/(Fintype.card Last:ℝ)) :
    uniformMean (fun g : Fin (d+1)→({a // a∈V.val} ↪ Fin b) =>
      uniformProb (fun s => witnessSuccess T x (⟨U,f⟩ : UnweightedWitness A d b k) s ∧
        witnessSuccess T y (⟨V,g⟩ : UnweightedWitness A d b k) s)) *
      (Fintype.card Last:ℝ)^(2*k) ≤
      overlapLoss d b k (Fintype.card Last) Q *
        matchingPolynomial (fun p : {a // a∈U.val} × {a // a∈V.val} =>
          ((Fintype.card Last:ℝ)/((b-k+1:ℕ):ℝ)^(d+1))*overlapG T x y p.1.val p.2.val) := by
  classical
  let N := (Fintype.card Last:ℝ)
  let L := Q^2*N^(1/(2*((d+1):ℝ)))
  let w (p : {a // a∈U.val} × {a // a∈V.val}) := N*overlapG T x y p.1.val p.2.val
  have hN : 0<N := by dsimp [N]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card Last)
  have hL : 0≤L := by dsimp [L]; positivity
  have hw : ∀ p,0≤w p := fun p => mul_nonneg hN.le (overlapG_nonneg T x y _ _)
  have hh := position_average_bound (n:=d+1) (by omega) (show Fintype.card {a // a∈U.val}=k by simp [U.property])
    (show Fintype.card {a // a∈V.val}=k by simp [V.property]) hkb f L hL w hw
  have he (g : Fin (d+1)→({a // a∈V.val} ↪ Fin b)) :
      uniformProb (fun s => witnessSuccess T x (⟨U,f⟩ : UnweightedWitness A d b k) s ∧
        witnessSuccess T y (⟨V,g⟩ : UnweightedWitness A d b k) s)*N^(2*k) ≤
      L^(nonFullEdges (coloredOverlap f g)).card*∏ p∈allFullPairs (coloredOverlap f g),w p := by
    have h := (joint_witness_component_bound (⟨U,f⟩ : UnweightedWitness A d b k)
      (⟨V,g⟩ : UnweightedWitness A d b k) T x y Q hQ hsize).2
    rw [fullPairMatching_eq_allFullPairs,sharedSlots_eq_coloredOverlap_card] at h
    have hcard := pattern_card (coloredOverlap f g)
    change (d+1)*(allFullPairs (coloredOverlap f g)).card + (nonFullEdges (coloredOverlap f g)).card =
      (coloredOverlap f g).card at hcard
    have hc : (coloredOverlap f g).card - (d+1)*(allFullPairs (coloredOverlap f g)).card =
      (nonFullEdges (coloredOverlap f g)).card := by omega
    change _ ≤ L^((coloredOverlap f g).card-(d+1)*(allFullPairs (coloredOverlap f g)).card) *
      ∏ p∈allFullPairs (coloredOverlap f g),w p at h
    rw [hc] at h
    exact h
  have hm := uniformMean_mono he
  have he' : (fun g : Fin (d+1)→({a // a∈V.val} ↪ Fin b) =>
      uniformProb (fun s => witnessSuccess T x (⟨U,f⟩ : UnweightedWitness A d b k) s ∧
        witnessSuccess T y (⟨V,g⟩ : UnweightedWitness A d b k) s)*N^(2*k)) =
      fun g => N^(2*k)*uniformProb (fun s => witnessSuccess T x (⟨U,f⟩ : UnweightedWitness A d b k) s ∧
        witnessSuccess T y (⟨V,g⟩ : UnweightedWitness A d b k) s) := funext fun g=>mul_comm _ _
  rw [he',uniformMean_mul_const,mul_comm] at hm
  apply hm.trans
  have hD : (if d+1=1 then 1 else (1+L/((b-k+1:ℕ):ℝ))^((d+1)*k*k)) =
      overlapLoss d b k N Q := by
    unfold overlapLoss L
    by_cases hd : d=0 <;> simp [hd]
  rw [hD] at hh
  have hW : (fun p : {a // a∈U.val}×{a // a∈V.val} => w p/((b-k+1:ℕ):ℝ)^(d+1)) =
      fun p => (N/((b-k+1:ℕ):ℝ)^(d+1))*overlapG T x y p.1.val p.2.val := by
    funext p; unfold w; ring
  rw [hW] at hh
  exact hh

/-- Independent uniform first and second injections, as in source equation
(polynomial), for the fixed symbol sets. -/
theorem injection_mean_bound (T : SolvedTable X A Z Last) (x y : X)
    (U V : {S : Finset A // S.card=k}) (hkb : k≤b) (Q : ℝ) (hQ : 1≤Q)
    (hsize : ∀ i,1/(Fintype.card (Z i):ℝ)≤Q/(Fintype.card Last:ℝ)) :
    uniformMean (fun f : Fin (d+1)→({a // a∈U.val} ↪ Fin b) =>
      uniformMean (fun g : Fin (d+1)→({a // a∈V.val} ↪ Fin b) =>
      uniformProb (fun s => witnessSuccess T x (⟨U,f⟩ : UnweightedWitness A d b k) s ∧
        witnessSuccess T y (⟨V,g⟩ : UnweightedWitness A d b k) s))) *
      (Fintype.card Last:ℝ)^(2*k) ≤
      overlapLoss d b k (Fintype.card Last) Q *
        matchingPolynomial (fun p : {a // a∈U.val} × {a // a∈V.val} =>
          ((Fintype.card Last:ℝ)/((b-k+1:ℕ):ℝ)^(d+1))*overlapG T x y p.1.val p.2.val) := by
  classical
  have hU : Fintype.card {a // a∈U.val} ≤ Fintype.card (Fin b) := by simp [U.property,hkb]
  let _ : Nonempty ({a // a∈U.val} ↪ Fin b) := Function.Embedding.nonempty_of_card_le hU
  have h := uniformMean_mono (fun f : Fin (d+1)→({a // a∈U.val} ↪ Fin b) =>
    fixed_first_injection_mean_bound T x y U V hkb f Q hQ hsize)
  rw [uniformMean_const] at h
  have he : (fun f : Fin (d+1)→({a // a∈U.val} ↪ Fin b) =>
      uniformMean (fun g : Fin (d+1)→({a // a∈V.val} ↪ Fin b) =>
        uniformProb (fun s => witnessSuccess T x (⟨U,f⟩ : UnweightedWitness A d b k) s ∧
        witnessSuccess T y (⟨V,g⟩ : UnweightedWitness A d b k) s))*(Fintype.card Last:ℝ)^(2*k)) =
      fun f => (Fintype.card Last:ℝ)^(2*k)*uniformMean (fun g : Fin (d+1)→({a // a∈V.val} ↪ Fin b) =>
        uniformProb (fun s => witnessSuccess T x (⟨U,f⟩ : UnweightedWitness A d b k) s ∧
        witnessSuccess T y (⟨V,g⟩ : UnweightedWitness A d b k) s)) := funext fun _=>mul_comm _ _
  rw [he,uniformMean_mul_const,mul_comm] at h
  exact h

end SharpSparseBases
