module
public import SharpSparseBases.AlgorithmMachineMultiplierProduct
public import SharpSparseBases.AlgorithmClearedScoreBounds

/-! Exact repeated physical multiplier product, including one final
move of the reverse running word into its actual low-endian output. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.MultiplierProduct
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)

set_option linter.unusedSimpArgs false in
theorem finish_run (x out : List Bool) (r : Register) :
    Ticks (TM2.step machine) (x.length+2)
      (cfg (some .finish) r x [] [] [] out)
      (cfg none none [] [] [] [] (x.reverse++out)) := by
  induction x generalizing r out with
  | nil=>
    have h₁:TM2.step machine (cfg (some .finish) r [] [] [] [] out)=
      some (cfg (some .done) none [] [] [] [] out) := by
        simp [TM2.step,TM2.stepAux,machine,cfg,owners,result,go,Function.update]
    have h₂:TM2.step machine (cfg (some .done) none [] [] [] [] out)=
      some (cfg none none [] [] [] [] out) := rfl
    exact Ticks.cons h₁ (ticks_one h₂)
  | cons a x ih=>
    have h:TM2.step machine (cfg (some .finish) r (a::x) [] [] [] out)=
      some (cfg (some .finish) (some a) x [] [] [] (a::out)) := by
        simp [TM2.step,TM2.stepAux,machine,cfg,owners,result,go,Function.update]
        funext b
        cases b with
        | inl b=>cases b <;> rfl
        | inr b=>cases b <;> rfl
    exact (by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons h (ih (a::out) (some a)))

set_option linter.unusedSimpArgs false in
theorem finish (w x : ℕ) :
    Ticks (TM2.step machine) (w+3) (input w x []) (output w x) := by
  have h₁ : TM2.step machine (input w x [])=
      some (cfg (some .finish) (some false) (bits w x).reverse [] [] [] []) := by
    simp [TM2.step,TM2.stepAux,machine,input,cfg,owners,wire,stream,Function.update]
    funext b
    cases b with
    | inl b=>cases b <;> rfl
    | inr b=>cases b <;> rfl
  have h₂:=finish_run (bits w x).reverse [] (some false)
  simp only [List.length_reverse,bits_length,List.reverse_reverse,List.append_nil] at h₂
  exact (by simpa [output,show w+3=w+2+1 by omega] using Ticks.cons h₁ h₂)

private theorem prod_pos (ys : List ℕ) (h : ∀ y∈ys,0<y) : 0<ys.prod := by
  induction ys with
  | nil=>decide
  | cons y ys ih=>exact Nat.mul_pos (h y (by simp)) (ih (fun y hy=>h y (by simp [hy])))

theorem encoded (w x : ℕ) (ys : List ℕ) (hx:x<2^w)
    (hy : ∀ y∈ys,0<y ∧ y<2^w) (hprod:x*ys.prod<2^w) :
    ∃ n≤ys.length*(20*w^2+21*w+9)+w+3,
      Ticks (TM2.step machine) n (input w x ys) (output w (x*ys.prod)) := by
  induction ys generalizing x with
  | nil=>exact ⟨w+3,by simp,by simpa using finish w x⟩
  | cons y ys ih=>
    have hpos:=prod_pos ys (fun y hy'=> (hy y (by simp [hy'])).1)
    have htail : x*y*ys.prod<2^w:=by simpa [List.prod_cons,Nat.mul_assoc] using hprod
    have hxy : x*y<2^w :=
      (Nat.le_mul_of_pos_right (x*y) hpos).trans_lt htail
    obtain ⟨n,hn,ht⟩:=one_factor w x y ys hx (hy y (by simp)).2 hxy
    obtain ⟨m,hm,hs⟩:=ih (x*y) hxy (fun y hy'=>hy y (by simp [hy'])) htail
    refine ⟨n+m,?_,?_⟩
    · simp only [List.length_cons,Nat.add_mul,one_mul]
      omega
    · simp only [List.prod_cons,←Nat.mul_assoc]
      exact ticks_join ht hs

end SharpSparseBases.Algorithm.Binary.MultiplierProduct
