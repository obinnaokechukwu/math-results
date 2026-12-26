module
public import SharpSparseBases.AlgorithmMachineLocalGridJobs
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobs
open scoped BigOperators
universe u
variable {d a:ℕ} {b:Fin d→ℕ} {Z:Fin d→Type u} {X Y:Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)]

def effectiveDen (S:GridSupports Z b) (B RT:ℚ) (q:Job X Y b a):ℕ :=
  den S q * (coefficient B RT q).den

def commonDen (S:GridSupports Z b) (B RT:ℚ) (a:ℕ):ℕ :=
  ∏ q:Job X Y b a,effectiveDen S B RT q

noncomputable def complement (S:GridSupports Z b) (B RT:ℚ) (q:Job X Y b a):ℕ :=
  by classical exact ∏ j∈Finset.univ.erase q,effectiveDen S B RT j

noncomputable def clearedMag (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT:ℚ) (q:Job X Y b a):ℕ :=
  num F S base q * (coefficient B RT q).num.natAbs * complement S B RT q

noncomputable def positivePart (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT:ℚ) (a:ℕ):ℕ :=
  ∑ q:Job X Y b a,if 0≤(coefficient B RT q).num then clearedMag F S base B RT q else 0

noncomputable def negativePart (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT:ℚ) (a:ℕ):ℕ :=
  ∑ q:Job X Y b a,if 0≤(coefficient B RT q).num then 0 else clearedMag F S base B RT q

omit [Fintype X] [Fintype Y] [DecidableEq Y] [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)] in
theorem effectiveDen_pos (S:GridSupports Z b) (base:SupportAssignment S) (B RT:ℚ) (q:Job X Y b a):
    0<effectiveDen S B RT q:=Nat.mul_pos (den_pos S base q) (coefficient B RT q).den_pos

omit [DecidableEq Y] [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)] in
theorem commonDen_pos (S:GridSupports Z b) (base:SupportAssignment S) (B RT:ℚ) (a:ℕ):
    0<commonDen (X:=X) (Y:=Y) S B RT a:=Finset.prod_pos fun q _=>effectiveDen_pos S base B RT q

omit [DecidableEq Y] [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)] in
theorem commonDen_split (S:GridSupports Z b) (B RT:ℚ) (q:Job X Y b a):
    effectiveDen S B RT q*complement S B RT q=commonDen (X:=X) (Y:=Y) S B RT a:=
  by
    classical
    exact Finset.mul_prod_erase (Finset.univ:Finset (Job X Y b a)) (effectiveDen S B RT) (Finset.mem_univ q)

omit [DecidableEq Y] [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)] in
theorem complement_pos (S:GridSupports Z b) (base:SupportAssignment S) (B RT:ℚ) (q:Job X Y b a):
    0<complement S B RT q:=Finset.prod_pos fun j _=>effectiveDen_pos S base B RT j

omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem signedMag_exact (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT:ℚ) (q:Job X Y b a):
    ( (if 0≤(coefficient B RT q).num then (clearedMag F S base B RT q:ℚ) else 0) -
      (if 0≤(coefficient B RT q).num then 0 else (clearedMag F S base B RT q:ℚ)) ) /
      commonDen (X:=X) (Y:=Y) S B RT a=coefficient B RT q*mean F S base q := by
  classical
  rw [←commonDen_split S B RT q,mean_fraction]
  unfold effectiveDen clearedMag
  have hc:(complement S B RT q:ℚ)≠0:=by exact_mod_cast (complement_pos S base B RT q).ne'
  have hd:(den S q:ℚ)≠0:=by exact_mod_cast (den_pos S base q).ne'
  have he:((coefficient B RT q).den:ℚ)≠0:=by exact_mod_cast (coefficient B RT q).den_nz
  by_cases h:0≤(coefficient B RT q).num
  · simp only [h,ite_true,sub_zero,Nat.cast_mul]
    have hInt:((coefficient B RT q).num.natAbs:ℤ)=(coefficient B RT q).num:=by rw [Int.natCast_natAbs,abs_of_nonneg h]
    have hAbs:((coefficient B RT q).num.natAbs:ℚ)=((coefficient B RT q).num:ℚ):=by simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun z:ℤ=>(z:ℚ)) hInt
    rw [hAbs]
    conv_rhs => rw [←Rat.num_div_den (coefficient B RT q)]
    field_simp
  · simp only [h,ite_false,zero_sub,Nat.cast_mul]
    have hInt:((coefficient B RT q).num.natAbs:ℤ)= -(coefficient B RT q).num:=by rw [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge h)]
    have hAbs:((coefficient B RT q).num.natAbs:ℚ)= -((coefficient B RT q).num:ℚ):=by simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun z:ℤ=>(z:ℚ)) hInt
    rw [hAbs]
    conv_rhs => rw [←Rat.num_div_den (coefficient B RT q)]
    field_simp

omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem cleared_grid_score (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT:ℚ) (a:ℕ):
    ((positivePart F S base B RT a:ℚ)-(negativePart F S base B RT a:ℚ))/commonDen (X:=X) (Y:=Y) S B RT a =
      gridEvaluate F S base a B RT := by
  rw [gridEvaluate_jobs]
  unfold positivePart negativePart
  push_cast
  rw [←Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q _
  exact signedMag_exact F S base B RT q

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)] in
theorem den_congr (S T:GridSupports Z b) (h:∀s,(S s).card=(T s).card) (q:Job X Y b a):
    den S q=den T q:=by
  unfold den
  rw [Fintype.card_pi,Fintype.card_pi]
  simp [h]

omit [DecidableEq Y] [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)] in
theorem commonDen_congr (S T:GridSupports Z b) (h:∀s,(S s).card=(T s).card) (B RT:ℚ) (a:ℕ):
    commonDen (X:=X) (Y:=Y) S B RT a=commonDen (X:=X) (Y:=Y) T B RT a:=by
  unfold commonDen effectiveDen
  simp [den_congr S T h]

omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem grid_compare (F:Finset (GridCell X Y Z)) (S T:GridSupports Z b) (baseS:SupportAssignment S)
    (baseT:SupportAssignment T) (h:∀s,(S s).card=(T s).card) (B RT:ℚ) (a:ℕ):
    gridEvaluate F S baseS a B RT≤gridEvaluate F T baseT a B RT ↔
      positivePart F S baseS B RT a+negativePart F T baseT B RT a≤
        positivePart F T baseT B RT a+negativePart F S baseS B RT a := by
  rw [←cleared_grid_score F S baseS B RT,←cleared_grid_score F T baseT B RT,←commonDen_congr (X:=X) (Y:=Y) S T h]
  have hp:(0:ℚ)<commonDen (X:=X) (Y:=Y) S B RT a:=by exact_mod_cast commonDen_pos (X:=X) (Y:=Y) S baseS B RT a
  rw [div_le_div_iff_of_pos_right hp]
  constructor
  · intro h'
    exact_mod_cast (show ((positivePart F S baseS B RT a:ℚ)+(negativePart F T baseT B RT a:ℚ))≤
      (positivePart F T baseT B RT a:ℚ)+(negativePart F S baseS B RT a:ℚ) by linarith)
  · intro h'
    have hh:((positivePart F S baseS B RT a:ℚ)+(negativePart F T baseT B RT a:ℚ))≤
      (positivePart F T baseT B RT a:ℚ)+(negativePart F S baseS B RT a:ℚ):=by exact_mod_cast h'
    linarith

end SharpSparseBases.Algorithm.Binary.GridJobs
