module
public import SharpSparseBases.AlgorithmMachineWeightedTag
public import SharpSparseBases.AlgorithmWeightedChoice

/-! The actual source coefficient terms are represented by finite
membership test descriptors. Their list order, multipliers, caps and
queries are unchanged, and each token's factor is literally the finite
machine expansion of the membership test flags. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedTagSource
open SharpSparseBases.Algorithm
open WeightedGreedy WeightedMarked
inductive Kind (b N : ℕ)
 | hit (I : Finset (Fin N))
 | pair (I : Finset (Fin N)) (i j : Fin b) (a d : Fin N)
 | paired (I Ic J Jc : Finset (Fin N))
def tag {b N : ℕ} : Kind b N→ColumnToken b N→WeightedTag.Tag
 | .hit I,t => .hit false (decide (t.2∈I))
 | .pair I i j a d,t => .hit (decide (t.1=i∨t.1=j)) (decide (t.2∈I∧(t.1=i→t.2=a)∧(t.1=j→t.2=d)))
 | .paired I Ic J Jc,t => .paired (decide (t.2∈I)) (decide (t.2∈Ic)) (decide (t.2∈J)) (decide (t.2∈Jc))
structure Descr (b N : ℕ) where
  kind : Kind b N
  k : ℕ
  multiplier : ℚ
def term {b N : ℕ} (t : Descr b N) : CoefficientTerm (ColumnToken b N):=
  match t.kind with
  | .hit I=>hitScoreTerm I t.k t.multiplier
  | .pair I i j a d=>pairScoreTerm I t.k t.multiplier i j a d
  | .paired I Ic J Jc=>pairedScoreTerm I Ic J Jc t.k t.multiplier
theorem term_factor {b N : ℕ} (d : Descr b N) (t : ColumnToken b N) :
    (term d).factors t=WeightedTag.factor (tag d.kind t) := by
  rcases d with ⟨k,k',c⟩;cases k <;> rfl
def scale {b N : ℕ} (a : ℚ) (d : Descr b N) : Descr b N:=
  {d with multiplier:=a*d.multiplier}
theorem term_scale {b N : ℕ} (a : ℚ) (d : Descr b N) :
    term (scale a d)=scaleTerm a (term d) := by rcases d with ⟨k,k',c⟩;cases k <;> rfl
theorem map_scale {b N : ℕ} (a : ℚ) (ds : List (Descr b N)) :
    (ds.map (scale a)).map term=scaleTerms a (ds.map term) := by
  simp [scaleTerms,List.map_map,Function.comp_def,term_scale]
def penalty {N C b : ℕ} (k : ℕ) (I : Finset (Fin N))
    (marks : Fin N→Finset (Fin C)) : List (Descr b N) :=
  (List.ofFn fun i : Fin b =>
    (List.ofFn fun j : Fin b =>
      (List.ofFn fun a : Fin N =>
        List.ofFn fun d : Fin N =>
          ⟨.pair I i j a d,k,if i<j ∧ ¬Disjoint (marks a) (marks d) then 1 else 0⟩).flatten).flatten).flatten
theorem penalty_exact {N C b : ℕ} (k : ℕ) (I : Finset (Fin N))
    (marks : Fin N→Finset (Fin C)) :
    (penalty (b:=b) k I marks).map term=penaltyTerms k I marks := by
  simp [penalty,penaltyTerms,List.map_flatten,List.map_ofFn,Function.comp_def,pairTerm,term]
def jrow {N C b : ℕ} (g k : ℕ) (I : Finset (Fin N)) (marks : Fin N→Finset (Fin C)) : List (Descr b N):=
  ⟨.hit I,k,(g:ℚ)*k⟩::(penalty k I marks).map (scale (-((g:ℚ)*k)))
theorem jrow_exact {N C b : ℕ} (g k : ℕ) (I : Finset (Fin N)) (marks : Fin N→Finset (Fin C)) :
    (jrow (b:=b) g k I marks).map term=JrowTerms g k I marks := by
  simp only [jrow,JrowTerms,List.map_cons,map_scale,penalty_exact]
  rfl
def jterms {N C R b : ℕ} (g k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) : List (Descr b N):=
  (List.ofFn fun x=>jrow g k (I x) (marks x)).flatten
theorem jterms_exact {N C R b : ℕ} (g k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) :
    (jterms (b:=b) g k I marks).map term=Jterms g k I marks := by
  simp [jterms,Jterms,List.map_flatten,List.map_ofFn,Function.comp_def,jrow_exact]
def kterms {N C R b : ℕ} (k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) : List (Descr b N):=
  (List.ofFn fun c : Fin C =>
    (List.ofFn fun x : Fin R =>
      List.ofFn fun y : Fin R =>
        ⟨.paired (I x) (markColumns (I x) (marks x) c)
          (I y) (markColumns (I y) (marks y) c),k,1⟩).flatten).flatten
theorem kterms_exact {N C R b : ℕ} (k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) :
    (kterms (b:=b) k I marks).map term=Kterms k I marks := by
  simp [kterms,Kterms,List.map_flatten,List.map_ofFn,Function.comp_def,term]
def signed {N C R b : ℕ} (g k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) : List (Descr b N):=
  (jterms g k I marks).map (scale (2*Kmean b k I marks))++
  (kterms k I marks).map (scale (-Jmean b g k I marks))
theorem signed_exact {N C R b : ℕ} (g k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) :
    (signed (b:=b) g k I marks).map term=signedTerms b g k I marks := by
  simp only [signed,signedTerms,List.map_append,map_scale,jterms_exact,kterms_exact]

def supports {b N : ℕ} (d : Descr b N) (pre : List (ColumnToken b N))
    (rest : List (List (ColumnToken b N))) : List (List WeightedTag.Tag):=
  (pre.map fun t=>[tag d.kind t])++rest.map (List.map (tag d.kind))
theorem supports_exact {b N : ℕ} (d : Descr b N) (pre : List (ColumnToken b N))
    (rest : List (List (ColumnToken b N))) :
    ((supports d pre rest).map (List.flatMap WeightedTag.factor))=
      aggregate (sampleOf (term d).factors pre rest) := by
  simp [supports,aggregate,sampleOf,List.map_append,List.map_map,Function.comp_def,term_factor]
  intro a ha
  clear ha
  induction a with
  | nil=>rfl
  | cons t ts ih=>simp [term_factor,ih]

end SharpSparseBases.Algorithm.Binary.WeightedTagSource
