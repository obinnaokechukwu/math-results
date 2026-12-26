module
public import SharpSparseBases.AlgorithmMachineSelectedMultiplier

/-! Exact selected multiplier from one stored normalized denominator
table and the actual source term index. This excludes exactly its own
denominator and yields the physical reverse cleared numerator word. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SelectedMultiplier
open Turing
open ConditionalTM2 (Ticks)

def denominators {α : Type} (ts : List (CoefficientTerm α)) : List ℕ :=
  ts.map fun t=>t.multiplier.den

theorem multiplier_at {α : Type} (pre post : List (CoefficientTerm α)) (t : CoefficientTerm α) :
    (MultiplierProduct.multiplierFactors (pre++t::post))[pre.length]?=
      some (t,denominators (pre++post)) := by
  induction pre with
  | nil=>rfl
  | cons a pre ih=>
    simp only [List.cons_append,MultiplierProduct.multiplierFactors,List.length_cons,List.getElem?_cons_succ,List.getElem?_map]
    rw [ih]
    rfl

theorem cleared_at {α : Type} (pre post : List (CoefficientTerm α)) (t : CoefficientTerm α) :
    (clearedTerms (pre++t::post))[pre.length]?=
      some (t.multiplier.num*((denominators (pre++post)).prod:ℤ),t) := by
  rw [←MultiplierProduct.multiplierFactors_exact,List.getElem?_map,multiplier_at]
  rfl

theorem actual_cleared_at {α : Type} (pre post : List (CoefficientTerm α)) (t : CoefficientTerm α)
    (A V : ℕ)
    (hn : ∀ u∈pre++t::post,u.multiplier.num.natAbs≤2^A)
    (hd : ∀ u∈pre++t::post,u.multiplier.den≤2^A)
    (hV : (pre++t::post).length*A<V) :
    let ds:=denominators (pre++t::post)
    let other:=denominators (pre++post)
    let mag:=(t.multiplier.num*((other.prod):ℤ)).natAbs
    ∃ n≤3*(MultiplierProduct.wire V ds).length+pre.length+5+
      other.length*(20*V^2+21*V+9)+2*V+7,
      Ticks (TM2.step machine) n (input V t.multiplier.num.natAbs pre.length ds)
        (output V mag ds) := by
  intro ds other mag
  have ht:t∈pre++t::post:=by simp
  have hlen : 1≤(pre++t::post).length:=by simp;omega
  have hA : A<V:=by
    have hh:=Nat.mul_le_mul_right A hlen
    omega
  have hbase := Nat.pow_lt_pow_right (a:=2) (by decide) hA
  have he := cleared_at pre post t
  have hmem : (t.multiplier.num*((other.prod):ℤ),t)∈clearedTerms (pre++t::post) :=
    List.mem_iff_getElem?.mpr ⟨pre.length,he⟩
  have hfit := (clearedTerms_weight _ A hn hd _ hmem).trans_lt (Nat.pow_lt_pow_right (by decide) hV)
  rw [Int.natAbs_mul,Int.natAbs_natCast] at hfit
  have hother : ∀ y∈other,0<y ∧ y<2^V := by
    intro y hy
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hy
    have hu' : u∈pre++t::post:=by
      rcases List.mem_append.mp hu with hu|hu <;> simp [hu]
    exact ⟨u.multiplier.den_pos,(hd u hu').trans_lt hbase⟩
  have he' : ds=denominators pre++t.multiplier.den::denominators post := by
    simp [ds,denominators]
  have ho : other=denominators pre++denominators post := by simp [other,denominators]
  have hmag : mag=t.multiplier.num.natAbs*other.prod := by
    change (t.multiplier.num*(other.prod:ℤ)).natAbs=_
    rw [Int.natAbs_mul,Int.natAbs_natCast]
  rw [ho] at hother hfit
  have hh:=encoded V t.multiplier.num.natAbs (denominators pre) (denominators post) t.multiplier.den
    ((hn t ht).trans_lt hbase) hother hfit
  rw [hmag,he',ho]
  simpa [denominators] using hh

end SharpSparseBases.Algorithm.Binary.SelectedMultiplier
