module
public import SharpSparseBases.AlgorithmMachineScoreLoopHead

/-! # Repeated physical signed score calculation
Every job is read from the same physical packet stream. The same
actual address, DP, lookup, multiply/add and retirement banks are
reused. Positive and negative accumulators remain physically distinct;
no signed rational oracle or free reset. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ScoreLoop
set_option synthInstance.maxSize 1000
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)

def sumPos (js : List Job) : ℕ :=
  (js.map fun j=>if j.sign then j.contribution else 0).sum
def sumNeg (js : List Job) : ℕ :=
  (js.map fun j=>if j.sign then 0 else j.contribution).sum
def price (js : List Job) : ℕ := (js.map Job.price).sum+2

set_option linter.unusedSimpArgs false in
theorem finish (v pos neg : ℕ) :
    Ticks (TM2.step machine) 2 (input v pos neg []) (output v pos neg) := by
  have h₁ : TM2.step machine (input v pos neg [])=
      some (cfg (some .done) (some false) (bits v pos) (bits v neg) []) := by
    simp [TM2.step,TM2.stepAux,machine,input,cfg,owners,stream,Function.update]
    funext k
    cases k with
    | inl k=>rfl
    | inr k=>cases k <;> rename_i j <;> cases j <;> rfl
  have h₂ : TM2.step machine (cfg (some .done) (some false) (bits v pos) (bits v neg) [])=
      some (output v pos neg) := rfl
  exact Ticks.cons h₁ (ticks_one h₂)

theorem encoded (v pos neg : ℕ) (js : List Job)
    (hj : ∀ j∈js,j.Valid ∧ j.accWidth=v)
    (hp : pos+sumPos js<2^v) (hn : neg+sumNeg js<2^v) :
    ∃ n≤price js,Ticks (TM2.step machine) n (input v pos neg js)
      (output v (pos+sumPos js) (neg+sumNeg js)) := by
  induction js generalizing pos neg with
  | nil=>exact ⟨2,by simp [price],by simpa [sumPos,sumNeg] using finish v pos neg⟩
  | cons j js ih=>
    have hlegal:=hj j (by simp)
    have hP:sumPos (j::js)=(if j.sign then j.contribution else 0)+sumPos js:=rfl
    have hN:sumNeg (j::js)=(if j.sign then 0 else j.contribution)+sumNeg js:=rfl
    rw [hP] at hp
    rw [hN] at hn
    have hfit:j.contribution+(if j.sign then pos else neg)<2^v := by
      cases h:j.sign <;> simp_all <;> omega
    obtain ⟨n,h₁,ht⟩:=encoded_head j v pos neg (js.flatMap Job.wire++[false])
      hlegal.1 hlegal.2 hfit
    let p:=if j.sign then j.contribution+pos else pos
    let q:=if j.sign then neg else j.contribution+neg
    have hp':p+sumPos js<2^v := by cases h:j.sign <;> simp_all [p] ;omega
    have hq':q+sumNeg js<2^v := by cases h:j.sign <;> simp_all [q] ;omega
    obtain ⟨m,h₂,hs⟩:=ih p q (fun k hk=>hj k (by simp [hk])) hp' hq'
    have he₁ : input v pos neg (j::js)=cfg (some .next) none (bits v pos) (bits v neg)
        (j.wire++(js.flatMap Job.wire++[false])) := by simp [input,List.append_assoc]
    have he₂ : p+sumPos js=pos+sumPos (j::js) := by rw [hP];cases h:j.sign <;> simp [p,h] ;omega
    have he₃ : q+sumNeg js=neg+sumNeg (j::js) := by rw [hN];cases h:j.sign <;> simp [q,h] ;omega
    rw [he₂,he₃] at hs
    refine ⟨n+m,?_,?_⟩
    · have he : price (j::js)=j.price+price js:=by simp [price,Nat.add_assoc]
      rw [he]
      omega
    · rw [he₁]
      exact ticks_join ht hs

end SharpSparseBases.Algorithm.Binary.ScoreLoop
