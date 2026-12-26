module
public import SharpSparseBases.AlgorithmSampleTrials
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRootMachine
theorem ceilRoot_spec (k N:ℕ) (hk:0<k) (hN:0<N):
    1≤ceilRoot k N ∧ ceilRoot k N≤N ∧ N≤(ceilRoot k N)^k ∧ ∀x<ceilRoot k N,x^k<N:=by
  have hNpow:N≤N^k:=by
    calc N=N^1:=by simp
         _≤N^k:=Nat.pow_le_pow_right hN (by omega)
  let p:=fun x:ℕ=>decide (N≤x^k)
  have he:∃ v,(List.range (N+1)).find? p=some v:=by
    cases e:(List.range (N+1)).find? p with
    | some v=>exact ⟨v,rfl⟩
    | none=>
      have h:=List.find?_eq_none.mp e N (by simp)
      simp [p,hNpow] at h
  obtain ⟨v,he⟩:=he
  obtain ⟨hfit,i,hi,hix,hprev⟩:=List.find?_eq_some_iff_getElem.mp he
  have hiv:i=v:=by simpa using hix
  subst i
  have hpos:0<v:=by
    by_contra hn
    have e:v=0:=by omega
    subst v
    simp [p,zero_pow (Nat.ne_of_gt hk),Nat.not_le.mpr hN] at hfit
  have hroot:ceilRoot k N=v:=by unfold ceilRoot;change ((List.range (N+1)).find? p).getD N=v;rw [he];rfl
  rw [hroot]
  refine ⟨hpos,by simpa using hi,of_decide_eq_true hfit,?_⟩
  intro x hx
  have h:=hprev x hx
  simp [p] at h
  exact h
end SharpSparseBases.Algorithm.Binary.GridRootMachine
