module
public import SharpSparseBases.AlgorithmMachineLocalRank
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LocalOdometer
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)

abbrev State (K:ℕ):=Banks K×Banks K
def rank {K:ℕ} (s:State K):ℕ :=
  if h:0<K then rankFrom ⟨0,h⟩ s.1 s.2 else 0

def capacity {K:ℕ} (s:State K):ℕ :=
  if h:0<K then capacityFrom ⟨0,h⟩ s.1 s.2 else 1

def next {K:ℕ} (s:State K):State K:=(advance s.1 s.2).2

def overflow {K:ℕ} (s:State K):Bool:=(advance s.1 s.2).1

theorem rank_lt_capacity {K:ℕ} (s:State K):rank s<capacity s:=by
  by_cases h:0<K
  · simp only [rank,capacity,dite_eq_left h];exact rankFrom_lt_capacity _ _ _
  · simp [rank,capacity,h]

theorem next_radix {K:ℕ} (s:State K) (j:Fin K):radix (next s).1 (next s).2 j=radix s.1 s.2 j:=by
  have h:0<K:=by have:=j.isLt; omega
  simp only [next,advance,dite_eq_left h]
  exact advanceFrom_capacity ⟨0,h⟩ s.1 s.2 j

theorem next_capacity {K:ℕ} (s:State K):capacity (next s)=capacity s:=by
  by_cases h:0<K
  · simp only [capacity,dite_eq_left h]
    exact capacityFrom_congr_radix _ _ _ _ _ (next_radix s)
  · simp [capacity,h]

theorem next_rank {K:ℕ} (s:State K):
    (overflow s=true → rank (next s)=0 ∧ rank s+1=capacity s) ∧
    (overflow s=false → rank (next s)=rank s+1 ∧ rank s+1<capacity s) := by
  by_cases h:0<K
  · simpa only [overflow,rank,capacity,next,advance,dite_eq_left h] using advanceFrom_rank ⟨0,h⟩ s.1 s.2
  · simp [overflow,rank,capacity,advance,h]

def initialState {K:ℕ} (r:Fin K→ℕ):State K:=(fun _=>[],fun i=>List.replicate (r i-1) false)

theorem initial_radix {K:ℕ} (r:Fin K→ℕ) (h:∀i,0<r i) (j:Fin K):
    radix (initialState r).1 (initialState r).2 j=r j:=by
  simp [initialState,radix];have:=h j;omega

theorem rankFrom_zero {K:ℕ} (i:Fin K) (L H:Banks K) (h:∀j,L j=[]):rankFrom i L H=0:=by
  rw [rankFrom,h i,List.length_nil]
  by_cases hi:i.val+1<K
  · rw [dite_eq_left hi,rankFrom_zero ⟨i.val+1,hi⟩ L H h,mul_zero,zero_add]
  · simp [hi]
termination_by K-i.val
decreasing_by omega

theorem initial_rank {K:ℕ} (r:Fin K→ℕ): rank (initialState r)=0:=by
  by_cases h:0<K
  · simp only [rank,dite_eq_left h];exact rankFrom_zero _ _ _ (fun _=>rfl)
  · simp [rank,h]

theorem capacityFrom_prod {K:ℕ} (i:Fin K) (L H:Banks K):
    capacityFrom i L H=((List.ofFn fun j=>radix L H j).drop i.val).prod:=by
  have hi:i.val<(List.ofFn fun j=>radix L H j).length:=by simp
  rw [capacityFrom,List.drop_eq_getElem_cons hi,List.getElem_ofFn,List.prod_cons]
  by_cases h:i.val+1<K
  · rw [dite_eq_left h,capacityFrom_prod ⟨i.val+1,h⟩]
  · rw [dite_eq_right h]
    have he:(List.ofFn fun j=>radix L H j).drop (i.val+1)=[]:=by
      apply List.drop_eq_nil_iff.mpr
      simp;omega
    simp [he]
termination_by K-i.val
decreasing_by omega

theorem initial_capacity {K:ℕ} (r:Fin K→ℕ) (h:∀i,0<r i):
    capacity (initialState r)=(List.ofFn r).prod:=by
  by_cases hK:0<K
  · rw [capacity,dite_eq_left hK,capacityFrom_prod]
    simp only [List.drop_zero,initial_radix r h]
  · have h0:K=0:=by omega
    subst K
    simp [capacity]

def iterate {K:ℕ} (s:State K):ℕ→State K
  | 0=>s
  | n+1=>next (iterate s n)

theorem iterate_radix {K:ℕ} (s:State K) (n:ℕ) (j:Fin K):
    radix (iterate s n).1 (iterate s n).2 j=radix s.1 s.2 j:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [iterate,next_radix,ih]

theorem iterate_capacity {K:ℕ} (s:State K) (n:ℕ):
    capacity (iterate s n)=capacity s:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [iterate,next_capacity,ih]

theorem iterate_rank {K:ℕ} (r:Fin K→ℕ) (n:ℕ)
    (h:n<capacity (initialState r)):rank (iterate (initialState r) n)=n:=by
  induction n with
  | zero=>exact initial_rank r
  | succ n ih=>
    have he:=ih (by omega)
    have hc:=iterate_capacity (initialState r) n
    let s:=iterate (initialState r) n
    have hr:=next_rank s
    cases ho:overflow s with
    | true=>
      have hh:rank s+1=capacity s:=(hr.1 ho).2
      change rank s=n at he
      change capacity s=capacity (initialState r) at hc
      omega
    | false=>
      change rank (next s)=n+1
      rw [(hr.2 ho).1]
      exact congrArg (·+1) he

theorem iterate_overflow {K:ℕ} (r:Fin K→ℕ) (n:ℕ)
    (h:n<capacity (initialState r)):overflow (iterate (initialState r) n)=
      decide (n+1=capacity (initialState r)):=by
  have he:=iterate_rank r n h
  have hc:=iterate_capacity (initialState r) n
  have hh:=next_rank (iterate (initialState r) n)
  cases ho:overflow (iterate (initialState r) n)
  · have ht: n+1<capacity (initialState r):=by
      have hlt:=(hh.2 ho).2
      omega
    simp [show n+1≠capacity (initialState r) by omega]
  · have ht:n+1=capacity (initialState r):=by
      have hEq:=(hh.1 ho).2
      omega
    simp [ht]

theorem actual_iterate_step {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (U n:ℕ)
    (hU:∀i,r i≤U) (v:Reg):
    let s:=iterate (initialState r) n
    let z:=iterate (initialState r) (n+1)
    ∃ t≤K*(U+2)+1,Ticks (TM2.step machine) t
      (cfg (firstPhase K) v s.1 s.2) (haltCfg (overflow s) z.1 z.2) := by
  dsimp only
  apply advance_encoded _ _ _ U
  intro j
  have he:=iterate_radix (initialState r) n j
  rw [initial_radix r hr] at he
  unfold radix at he
  have:=hU j
  omega

end SharpSparseBases.Algorithm.Binary.LocalOdometer
