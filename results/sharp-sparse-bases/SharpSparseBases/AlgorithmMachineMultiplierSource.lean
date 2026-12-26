module
public import SharpSparseBases.AlgorithmMachineMultiplierProductLoop

/-! Actual cleared multiplier magnitude as a repeated product of the
literal numerator magnitude and every other literal positive denominator.
The source list order is preserved, and the exact clearedTerms values
are obtained by the physical multiplication loop. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.MultiplierProduct
open Turing
open ConditionalTM2 (Ticks)

def multiplierFactors {α : Type} : List (CoefficientTerm α)→List (CoefficientTerm α×List ℕ)
  | []=>[]
  | t::ts=>(t,ts.map fun u=>u.multiplier.den)::
    (multiplierFactors ts).map fun p=>(p.1,t.multiplier.den::p.2)

theorem multiplierFactors_exact {α : Type} (ts : List (CoefficientTerm α)) :
    (multiplierFactors ts).map (fun p=>(p.1.multiplier.num*(p.2.prod:ℤ),p.1))=clearedTerms ts := by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>
    simp only [multiplierFactors,List.map_cons,List.map_map]
    change (t.multiplier.num*(multiplierDen ts:ℤ),t)::_=_
    rw [clearedTerms,←ih,List.cons.injEq]
    refine ⟨rfl,?_⟩
    rw [List.map_map]
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply]
    congr 1
    rw [List.prod_cons,Nat.cast_mul]
    ring

theorem multiplierFactors_member {α : Type} (ts : List (CoefficientTerm α)) :
    ∀ p∈multiplierFactors ts,p.1∈ts ∧
      (∀ y∈p.2, ∃ t∈ts,y=t.multiplier.den) ∧ p.2.length+1=ts.length := by
  induction ts with
  | nil=>simp [multiplierFactors]
  | cons t ts ih=>
    intro p hp
    rw [multiplierFactors,List.mem_cons] at hp
    rcases hp with rfl|hp
    · refine ⟨by simp,?_,by simp⟩
      intro y hy
      obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hy
      exact ⟨u,by simp [hu],rfl⟩
    · obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
      obtain ⟨hq',hy,hlen⟩:=ih q hq
      refine ⟨by simp [hq'],?_,by simp;omega⟩
      intro y hp
      rw [List.mem_cons] at hp
      rcases hp with rfl|hp
      · exact ⟨t,by simp,rfl⟩
      · obtain ⟨u,hu,he⟩:=hy y hp
        exact ⟨u,by simp [hu],he⟩

theorem actual_cleared_magnitude {α : Type} (ts : List (CoefficientTerm α))
    (p : CoefficientTerm α×List ℕ) (hp : p∈multiplierFactors ts) (A V : ℕ)
    (hn : ∀ t∈ts,t.multiplier.num.natAbs≤2^A)
    (hd : ∀ t∈ts,t.multiplier.den≤2^A)
    (hV : ts.length*A<V) :
    ∃ n≤p.2.length*(20*V^2+21*V+9)+V+3,
      Ticks (TM2.step machine) n (input V p.1.multiplier.num.natAbs p.2)
        (output V (p.1.multiplier.num*(p.2.prod:ℤ)).natAbs) := by
  obtain ⟨ht,hy,hlen⟩:=multiplierFactors_member ts p hp
  have hts : 1≤ts.length:=by omega
  have hA : A<V := by
    have h:=Nat.mul_le_mul_right A hts
    omega
  have hbase:=Nat.pow_lt_pow_right (a:=2) (by decide) hA
  have hterm : (p.1.multiplier.num*(p.2.prod:ℤ),p.1)∈clearedTerms ts := by
    rw [←multiplierFactors_exact]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩
  have hfit := (clearedTerms_weight ts A hn hd _ hterm).trans_lt
    (Nat.pow_lt_pow_right (by decide) hV)
  rw [Int.natAbs_mul,Int.natAbs_natCast] at hfit ⊢
  exact encoded V p.1.multiplier.num.natAbs p.2 ((hn p.1 ht).trans_lt hbase)
    (by
      intro y h
      obtain ⟨t,ht,he⟩:=hy y h
      rw [he]
      exact ⟨t.multiplier.den_pos,(hd t ht).trans_lt hbase⟩)
    hfit

end SharpSparseBases.Algorithm.Binary.MultiplierProduct
