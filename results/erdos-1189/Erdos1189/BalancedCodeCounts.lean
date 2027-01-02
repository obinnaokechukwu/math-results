module
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

/-- Equal-as-possible literal split of p-d rows among h code coordinates. -/
def balancedCodeCount (p d h:ℕ) (v:Fin h) : ℕ :=
  (p-d)/h + if v.val<(p-d)%h then 1 else 0

theorem balancedCodeCount_sum (p d h:ℕ) (hh:0<h) :
    (∑ v:Fin h,balancedCodeCount p d h v)=p-d := by
  let r:Fin h:=⟨(p-d)%h,Nat.mod_lt _ hh⟩
  have hF:(univ : Finset (Fin h)).filter (fun v=>v.val<(p-d)%h)=Iio r:=by
    ext v
    simp only [mem_filter,mem_univ,true_and,mem_Iio]
    rfl
  unfold balancedCodeCount
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  have hB:(∑ v:Fin h,if v.val<(p-d)%h then (1:ℕ) else 0)=(p-d)%h:=by
    rw [Finset.sum_boole,hF,Fin.card_Iio]
    rfl
  rw [hB]
  exact Nat.div_add_mod _ _

theorem balancedCodeCount_bounds (p d h:ℕ) (hh:0<h) (hd:0<d)
    (hp:2*d+2*h≤p) (v:Fin h) :
    (∑ v:Fin h,balancedCodeCount p d h v)<p ∧
    2*p<4*h*balancedCodeCount p d h v ∧ balancedCodeCount p d h v≤p := by
  have hsum:=balancedCodeCount_sum p d h hh
  have hMod:=Nat.mod_lt (p-d) hh
  have hDiv:=Nat.div_add_mod (p-d) h
  have hMul : h*((p-d)/h)≤h*balancedCodeCount p d h v:=
    Nat.mul_le_mul_left h (Nat.le_add_right _ _)
  have hLow:p<2*(h*((p-d)/h)):=by omega
  refine ⟨by omega,?_,?_⟩
  · rw [Nat.mul_assoc]
    omega
  have hsingle : balancedCodeCount p d h v≤∑ w:Fin h,balancedCodeCount p d h w:=
    single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ v)
  omega

end Erdos1189
