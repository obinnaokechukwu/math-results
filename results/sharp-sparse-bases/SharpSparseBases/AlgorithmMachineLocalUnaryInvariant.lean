module
public import SharpSparseBases.AlgorithmMachineLocalRankBijection
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LocalOdometer

def Canonical {K:ℕ} (s:State K):Prop:=
  ∀j,s.1 j=List.replicate (s.1 j).length false ∧ s.2 j=List.replicate (s.2 j).length false

theorem initial_canonical {K:ℕ} (r:Fin K→ℕ):Canonical (initialState r):=by
  intro j
  simp [initialState]

theorem advanceFrom_canonical {K:ℕ} (i:Fin K) (s:State K) (h:Canonical s):
    Canonical (advanceFrom i s.1 s.2).2:=by
  rcases s with ⟨L,H⟩
  change Canonical (advanceFrom i L H).2
  rw [advanceFrom]
  cases he:H i with
  | nil=>
    let L':=Function.update L i []
    let H':=Function.update H i (L i).reverse
    have hh:Canonical (L',H'):=by
      intro j
      by_cases hj:j=i
      · subst j
        have hL: (L i).reverse=List.replicate (L i).length false:=by
          have hLi:L i=List.replicate (L i).length false:=(h i).1
          rw [hLi,List.reverse_replicate,List.length_replicate]
        simp [L',H',hL]
      · simpa [L',H',hj] using h j
    by_cases hi:i.val+1<K
    · rw [dite_eq_left hi]
      exact advanceFrom_canonical ⟨i.val+1,hi⟩ (L',H') hh
    · rw [dite_eq_right hi]
      exact hh
  | cons x xs=>
    have hx:x=false:=by
      have hH: x::xs=List.replicate (xs.length+1) false:=by simpa [he] using (h i).2
      rw [List.replicate_succ] at hH
      exact (List.cons.inj hH).1
    have hxs:xs=List.replicate xs.length false:=by
      have hH: x::xs=List.replicate (xs.length+1) false:=by simpa [he] using (h i).2
      rw [List.replicate_succ] at hH
      exact (List.cons.inj hH).2
    intro j
    by_cases hj:j=i
    · subst j
      have hL: x::L i=List.replicate ((L i).length+1) false:=by rw [hx,List.replicate_succ,←(h i).1]
      simp only [Function.update_self,List.length_cons]
      exact ⟨hL,hxs⟩
    · simpa [hj] using h j
termination_by K-i.val
decreasing_by omega

theorem next_canonical {K:ℕ} (s:State K) (h:Canonical s):Canonical (next s):=by
  by_cases hK:0<K
  · simp only [next,advance,dite_eq_left hK];exact advanceFrom_canonical ⟨0,hK⟩ s h
  · simp [next,advance,hK,h]

theorem iterate_canonical {K:ℕ} (r:Fin K→ℕ) (n:ℕ):Canonical (iterate (initialState r) n):=by
  induction n with
  | zero=>exact initial_canonical r
  | succ n ih=>exact next_canonical _ ih

end SharpSparseBases.Algorithm.Binary.LocalOdometer
