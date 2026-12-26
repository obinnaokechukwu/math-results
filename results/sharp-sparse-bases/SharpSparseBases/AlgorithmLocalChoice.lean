module
public import SharpSparseBases.AlgorithmLocalScore
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm

theorem expectation_singleton_prefix {α : Type} (score : List α→ℚ)
    (pre fixed : List α) (ss : List (List α)) :
    expectation score pre ((fixed.map fun x=>[x])++ss) = expectation score (pre++fixed) ss := by
  induction fixed generalizing pre with
  | nil=>simp
  | cons x xs ih=>
    simp only [List.map_cons,List.cons_append,expectation_average,List.sum_cons,List.sum_nil,
      add_zero,List.length_cons,List.length_nil,Nat.zero_add,Nat.cast_one,div_one,List.map_nil]
    rw [ih,List.append_assoc]
    rfl

theorem fixedSupports_nonempty {α : Type} (pre : List α) (ss : List (List α))
    (h : AllNonempty ss) : AllNonempty ((pre.map fun x=>[x])++ss) := by
  intro s hs
  rcases List.mem_append.mp hs with hs|hs
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hs
    simp
  · exact h s hs

structure LocalTerm (α : Type) where
  mask : List Bool
  value : List α→ℚ

def localValue {α : Type} (term : LocalTerm α) (word : List α) : ℚ :=
  term.value (restrictMask term.mask word)

def localEvaluate {α : Type} (term : LocalTerm α) (pre : List α) (ss : List (List α)) : ℚ :=
  expectation term.value [] (supportMask term.mask ((pre.map fun x=>[x])++ss))

theorem localEvaluate_exact {α : Type} (term : LocalTerm α) (pre : List α) (ss : List (List α))
    (h : AllNonempty ss) (hl : term.mask.length=pre.length+ss.length) :
    localEvaluate term pre ss = expectation (localValue term) pre ss := by
  unfold localEvaluate localValue
  rw [←expectation_restrict term.value term.mask _ (fixedSupports_nonempty pre ss h)
      (by simpa using hl),expectation_singleton_prefix]
  rfl

def localScore {α : Type} (terms : List (LocalTerm α)) (word : List α) : ℚ :=
  (terms.map fun t=>localValue t word).sum

def localScoreEvaluate {α : Type} (terms : List (LocalTerm α)) (pre : List α)
    (ss : List (List α)) : ℚ := (terms.map fun t=>localEvaluate t pre ss).sum

theorem localScoreEvaluate_exact {α : Type} (terms : List (LocalTerm α)) (pre : List α)
    (ss : List (List α)) (h : AllNonempty ss)
    (hl : ∀ t∈terms,t.mask.length=pre.length+ss.length) :
    localScoreEvaluate terms pre ss = expectation (localScore terms) pre ss := by
  induction terms with
  | nil=>simp [localScoreEvaluate,localScore,expectation]
  | cons t ts ih=>
    simp only [localScoreEvaluate,List.map_cons,List.sum_cons]
    change localEvaluate t pre ss + localScoreEvaluate ts pre ss = _
    rw [localEvaluate_exact t pre ss h (hl t (by simp)),ih (fun t ht=>hl t (by simp [ht]))]
    -- the two summands are exactly the expectation of the additive score
    rw [show localScore (t::ts) = fun w=>localValue t w+localScore ts w from rfl,
      expectation_add]

def localChoose {α : Type} (terms : List (LocalTerm α)) (pre : List α)
    (ss : List (List α)) : Option (List α) := select (localScoreEvaluate terms) pre ss

theorem localChoose_correct {α : Type} (terms : List (LocalTerm α)) (pre : List α)
    (ss : List (List α)) (hne : AllNonempty ss)
    (hl : ∀ t∈terms,t.mask.length=pre.length+ss.length) :
    ∃ result,localChoose terms pre ss=some result ∧ result∈(draws ss).map (pre ++ ·) ∧
      localScoreEvaluate terms pre ss≤localScore terms result := by
  rw [localScoreEvaluate_exact terms pre ss hne hl]
  unfold localChoose
  induction ss generalizing pre with
  | nil=>exact ⟨pre,rfl,by simp [draws],by simp [expectation_nil]⟩
  | cons s ss ih=>
    have ht : AllNonempty ss := fun x hx=>hne x (by simp [hx])
    obtain ⟨x,hx⟩ := argmax_some (fun x=>localScoreEvaluate terms (pre++[x]) ss) (hne s (by simp))
    have hm := argmax_mem_max _ hx
    have hl' (x : α) : ∀ t∈terms,t.mask.length=(pre++[x]).length+ss.length := by
      intro t ht
      rw [hl t ht]
      simp
      omega
    obtain ⟨res,hr,hmem,hbound⟩ := ih (pre++[x]) ht (hl' x)
    refine ⟨res,?_,?_,?_⟩
    · simp only [select,hx,hr]
    · obtain ⟨rest,hrest,hres⟩ := List.mem_map.mp hmem
      refine List.mem_map.mpr ⟨x::rest,?_,?_⟩
      · exact List.mem_flatMap.mpr ⟨x,hm.1,List.mem_map.mpr ⟨rest,hrest,rfl⟩⟩
      · simpa only [List.append_assoc,List.singleton_append] using hres
    · have hEq : (fun y=>localScoreEvaluate terms (pre++[y]) ss) =
          (fun y=>expectation (localScore terms) (pre++[y]) ss) :=
        funext fun y=>localScoreEvaluate_exact terms _ _ ht (hl' y)
      rw [hEq] at hx
      exact (expectation_le_max _ _ _ _ hx).trans hbound

end SharpSparseBases.Algorithm
