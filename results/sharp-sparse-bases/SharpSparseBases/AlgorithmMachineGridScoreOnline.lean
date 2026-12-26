module
public import SharpSparseBases.AlgorithmMachineLocalGridClear
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridOnline
structure State where
  den:ℕ
  pos:ℕ
  neg:ℕ
deriving DecidableEq,Repr
structure Atom where
  positive:Bool
  num:ℕ
  den:ℕ
deriving DecidableEq,Repr

def zero:State:=⟨1,0,0⟩
def value (s:State):ℚ:=((s.pos:ℚ)-(s.neg:ℚ))/s.den
def atomValue (q:Atom):ℚ:=if q.positive then (q.num:ℚ)/q.den else -(q.num:ℚ)/q.den
def step (s:State) (q:Atom):State:=
  ⟨s.den*q.den,s.pos*q.den+(if q.positive then s.den*q.num else 0),
    s.neg*q.den+(if q.positive then 0 else s.den*q.num)⟩

theorem step_den (s:State) (q:Atom) : (step s q).den=s.den*q.den:=rfl

theorem step_value (s:State) (q:Atom) (hs:0<s.den) (hq:0<q.den):
    value (step s q)=value s+atomValue q:=by
  have hd:(s.den:ℚ)≠0:=by exact_mod_cast hs.ne'
  have he:(q.den:ℚ)≠0:=by exact_mod_cast hq.ne'
  cases h:q.positive <;> simp [value,atomValue,step,h] <;> field_simp <;> ring

theorem fold_den (s:State) (ts:List Atom) :
    (ts.foldl step s).den=s.den*(ts.map Atom.den).prod:=by
  induction ts generalizing s with
  | nil=>simp
  | cons q qs ih=>simp [ih,step_den,Nat.mul_assoc]

theorem fold_value (s:State) (ts:List Atom) (hs:0<s.den) (ht:∀q∈ts,0<q.den):
    value (ts.foldl step s)=value s+(ts.map atomValue).sum:=by
  induction ts generalizing s with
  | nil=>simp
  | cons q qs ih=>
    have hq:=ht q (by simp)
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    rw [ih _ (by rw [step_den];exact Nat.mul_pos hs hq) (fun p hp=>ht p (by simp [hp])),step_value s q hs hq]
    ring

open GridJobs
universe u
variable {d a:ℕ} {b:Fin d→ℕ} {Z:Fin d→Type u} {X Y:Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)]
def sourceAtom (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT:ℚ) (q:Job X Y b a):Atom:=
  ⟨decide (0≤(coefficient B RT q).num),num F S base q*(coefficient B RT q).num.natAbs,effectiveDen S B RT q⟩

omit [Fintype X] [Fintype Y] [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem sourceAtom_value (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT:ℚ) (q:Job X Y b a):atomValue (sourceAtom F S base B RT q)=coefficient B RT q*mean F S base q:=by
  rw [mean_fraction]
  unfold atomValue sourceAtom effectiveDen
  simp only [decide_eq_true_eq,Nat.cast_mul]
  have hd:(den S q:ℚ)≠0:=by exact_mod_cast (den_pos S base q).ne'
  have he:((coefficient B RT q).den:ℚ)≠0:=by exact_mod_cast (coefficient B RT q).den_pos.ne'
  split_ifs with h
  · have hInt:((coefficient B RT q).num.natAbs:ℤ)=(coefficient B RT q).num:=Int.natAbs_of_nonneg h
    have hAbs:((coefficient B RT q).num.natAbs:ℚ)=((coefficient B RT q).num:ℚ):=by simpa only [Int.cast_natCast] using congrArg (fun z:ℤ=>(z:ℚ)) hInt
    rw [hAbs]
    conv_rhs=>rw [←Rat.num_div_den (coefficient B RT q)]
    field_simp
  · have hInt:((coefficient B RT q).num.natAbs:ℤ)=-(coefficient B RT q).num:=by rw [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge h)]
    have hAbs:((coefficient B RT q).num.natAbs:ℚ)= -((coefficient B RT q).num:ℚ):=by simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun z:ℤ=>(z:ℚ)) hInt
    rw [hAbs]
    conv_rhs=>rw [←Rat.num_div_den (coefficient B RT q)]
    field_simp

omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem source_fold (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT:ℚ) (qs:List (Job X Y b a))
    (h:qs.Perm ((Finset.univ:Finset (Job X Y b a)).toList)):
    let s:=(qs.map (sourceAtom F S base B RT)).foldl step zero
    value s=gridEvaluate F S base a B RT ∧ s.den=commonDen (X:=X) (Y:=Y) S B RT a:=by
  dsimp only
  have hpos:∀q∈qs.map (sourceAtom F S base B RT),0<q.den:=by
    intro q hq;obtain ⟨j,_,rfl⟩:=List.mem_map.mp hq
    exact effectiveDen_pos S base B RT j
  constructor
  · rw [fold_value zero _ (by decide) hpos,gridEvaluate_jobs]
    simp only [value,zero,Nat.cast_zero,Nat.cast_one,sub_self,zero_div,zero_add,List.map_map]
    change (qs.map fun q=>atomValue (sourceAtom F S base B RT q)).sum=_
    simp_rw [sourceAtom_value]
    rw [(h.map (fun q=>coefficient B RT q*mean F S base q)).sum_eq,Finset.sum_map_toList]
  · rw [fold_den]
    simp only [zero,one_mul,List.map_map]
    change (qs.map (effectiveDen S B RT)).prod=_
    unfold commonDen
    rw [(h.map (effectiveDen S B RT)).prod_eq,Finset.prod_map_toList]

end SharpSparseBases.Algorithm.Binary.GridOnline
