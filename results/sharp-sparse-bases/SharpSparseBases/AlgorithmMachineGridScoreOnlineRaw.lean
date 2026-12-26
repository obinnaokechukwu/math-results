module
public import SharpSparseBases.AlgorithmMachineGridScoreOnline
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridOnline
open GridJobs
universe u
variable {d a:ℕ} {b:Fin d→ℕ} {Z:Fin d→Type u} {X Y:Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)]

-- No normalization/GCD oracle: raw numerator and denominator are the
-- actual integer parameters, including the source's total division at B=0.
def rawCoefficient (B RT:ℕ):Job X Y b a→Atom
  | .inl _=>⟨true,1,1⟩
  | .inr (.inl _)=>⟨false,1,1⟩
  | .inr (.inr q)=>if q.1=q.2.1 ∨ B=0 then ⟨true,0,1⟩ else ⟨false,RT,B⟩

omit [Fintype X] [Fintype Y] [DecidableEq Y] [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)] in
theorem rawCoefficient_value (B RT:ℕ) (q:Job X Y b a):
    atomValue (rawCoefficient B RT q)=coefficient B RT q:=by
  cases q with
  | inl q=>simp [rawCoefficient,coefficient,atomValue]
  | inr q=>
    cases q with
    | inl q=>simp [rawCoefficient,coefficient,atomValue]
    | inr q=>
      change atomValue (if q.1=q.2.1 ∨ B=0 then ⟨true,0,1⟩ else ⟨false,RT,B⟩)=
        (if q.1=q.2.1 then 0 else -((RT:ℚ)/B))
      by_cases h:q.1=q.2.1 <;> by_cases hz:B=0 <;> simp [h,hz,atomValue,neg_div]

omit [Fintype X] [Fintype Y] [DecidableEq Y] [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)] in
theorem rawCoefficient_pos (B RT:ℕ) (q:Job X Y b a):0<(rawCoefficient B RT q).den:=by
  cases q with
  | inl q=>simp [rawCoefficient]
  | inr q=>
    cases q with
    | inl q=>simp [rawCoefficient]
    | inr q=>
      change 0<(if q.1=q.2.1 ∨ B=0 then (⟨true,0,1⟩:Atom) else ⟨false,RT,B⟩).den
      split
      · decide
      · rename_i h;exact Nat.pos_of_ne_zero (fun hz=>h (Or.inr hz))

def rawAtom (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT:ℕ) (q:Job X Y b a):Atom:=
  let c:=rawCoefficient B RT q
  ⟨c.positive,num F S base q*c.num,den S q*c.den⟩

omit [Fintype X] [Fintype Y] [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem rawAtom_value (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT:ℕ) (q:Job X Y b a):
    atomValue (rawAtom F S base B RT q)=coefficient B RT q*mean F S base q:=by
  rw [←rawCoefficient_value B RT q,mean_fraction]
  unfold rawAtom atomValue
  simp only [Nat.cast_mul]
  split <;> simp_all [div_mul_div_comm,mul_comm,neg_div]

omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem raw_fold_source (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT:ℕ) (qs:List (Job X Y b a))
    (h:qs.Perm ((Finset.univ:Finset (Job X Y b a)).toList)):
    let s:=(qs.map (rawAtom F S base B RT)).foldl step zero
    value s=gridEvaluate F S base a B RT ∧ 0<s.den:=by
  dsimp only
  have hp (q:Atom) (hq:q∈qs.map (rawAtom F S base B RT)):0<q.den:=by
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hq
    exact Nat.mul_pos (den_pos S base j) (rawCoefficient_pos B RT j)
  constructor
  · rw [fold_value zero _ (by decide) hp,gridEvaluate_jobs]
    simp only [value,zero,Nat.cast_zero,Nat.cast_one,sub_self,zero_div,zero_add,List.map_map]
    change (qs.map fun q=>atomValue (rawAtom F S base B RT q)).sum=_
    simp_rw [rawAtom_value]
    rw [(h.map (fun q=>coefficient B RT q*mean F S base q)).sum_eq,Finset.sum_map_toList]
  · rw [fold_den]
    exact Nat.mul_pos (by decide) (List.prod_pos (fun x hx=>by obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hx;exact hp q hq))

omit [Fintype X] [Fintype Y] [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem raw_fold_den_congr (F:Finset (GridCell X Y Z)) (S T:GridSupports Z b) (baseS:SupportAssignment S)
    (baseT:SupportAssignment T) (h:∀s,(S s).card=(T s).card) (B RT:ℕ) (qs:List (Job X Y b a)):
    ((qs.map (rawAtom F S baseS B RT)).foldl step zero).den=
      ((qs.map (rawAtom F T baseT B RT)).foldl step zero).den :=by
  rw [fold_den,fold_den]
  simp only [List.map_map]
  congr 2
  apply List.map_congr_left
  intro q _
  change den S q*(rawCoefficient B RT q).den=den T q*(rawCoefficient B RT q).den
  rw [den_congr S T h]

end SharpSparseBases.Algorithm.Binary.GridOnline
