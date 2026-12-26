module
public import SharpSparseBases.AlgorithmMachineLocalAdvance
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LocalOdometer
open scoped BigOperators

def radix {K:ℕ} (L H:Banks K) (i:Fin K):ℕ:=(L i).length+(H i).length+1

def rankFrom {K:ℕ} (i:Fin K) (L H:Banks K):ℕ :=
  (L i).length+radix L H i*(if h:i.val+1<K then rankFrom ⟨i.val+1,h⟩ L H else 0)
termination_by K-i.val
decreasing_by omega

def capacityFrom {K:ℕ} (i:Fin K) (L H:Banks K):ℕ :=
  radix L H i*(if h:i.val+1<K then capacityFrom ⟨i.val+1,h⟩ L H else 1)
termination_by K-i.val
decreasing_by omega

theorem capacityFrom_pos {K:ℕ} (i:Fin K) (L H:Banks K):0<capacityFrom i L H := by
  rw [capacityFrom]
  apply Nat.mul_pos (by unfold radix;omega)
  split
  · exact capacityFrom_pos _ _ _
  · decide
termination_by K-i.val
decreasing_by omega

theorem rankFrom_lt_capacity {K:ℕ} (i:Fin K) (L H:Banks K):
    rankFrom i L H<capacityFrom i L H := by
  rw [rankFrom,capacityFrom]
  by_cases hi:i.val+1<K
  · rw [dite_eq_left hi,dite_eq_left hi]
    have hh:=rankFrom_lt_capacity ⟨i.val+1,hi⟩ L H
    have he : rankFrom ⟨i.val+1,hi⟩ L H+1≤capacityFrom ⟨i.val+1,hi⟩ L H:=by omega
    have hr:(L i).length<radix L H i:=by unfold radix;omega
    have hm:=Nat.mul_le_mul_left (radix L H i) he
    rw [Nat.mul_add,Nat.mul_one] at hm
    omega
  · rw [dite_eq_right hi,dite_eq_right hi]
    unfold radix
    omega
termination_by K-i.val
decreasing_by omega

theorem rankFrom_congr {K:ℕ} (i:Fin K) (L H L' H':Banks K)
    (h:∀ j,i.val≤j.val→L j=L' j ∧ H j=H' j) :
    rankFrom i L H=rankFrom i L' H' ∧ capacityFrom i L H=capacityFrom i L' H' := by
  have hi:=h i (by omega)
  have hr:radix L H i=radix L' H' i:=by rw [radix,radix,hi.1,hi.2]
  rw [rankFrom,rankFrom,capacityFrom,capacityFrom,hi.1,hr]
  by_cases hn:i.val+1<K
  · rw [dite_eq_left hn,dite_eq_left hn,dite_eq_left hn,dite_eq_left hn]
    obtain ⟨hh,hh'⟩:=rankFrom_congr ⟨i.val+1,hn⟩ L H L' H' (fun j hj=>h j (by change i.val + 1 ≤ j.val at hj; omega))
    rw [hh,hh']
    exact ⟨rfl,rfl⟩
  · simp [hn]
termination_by K-i.val
decreasing_by omega

theorem advanceFrom_preserves_before {K:ℕ} (i:Fin K) (L H:Banks K) (j:Fin K) (hj:j.val < i.val):
    (advanceFrom i L H).2.1 j=L j ∧ (advanceFrom i L H).2.2 j=H j := by
  rw [advanceFrom]
  have hne:j≠i:=by intro h;subst j;omega
  cases he:H i with
  | nil=>
    by_cases hi:i.val+1<K
    · rw [dite_eq_left hi]
      obtain ⟨hl,hh⟩:=advanceFrom_preserves_before ⟨i.val+1,hi⟩
        (Function.update L i []) (Function.update H i (L i).reverse) j (by change j.val < i.val + 1; omega)
      simpa [hne] using And.intro hl hh
    · simp [hi,hne]
  | cons x xs=>simp [hne]
termination_by K-i.val
decreasing_by omega

theorem advanceFrom_capacity {K:ℕ} (i:Fin K) (L H:Banks K) (j:Fin K):
    radix (advanceFrom i L H).2.1 (advanceFrom i L H).2.2 j=radix L H j := by
  classical
  rw [advanceFrom]
  cases he:H i with
  | nil=>
    have hr:radix (Function.update L i []) (Function.update H i (L i).reverse) j=radix L H j:=by
      by_cases hj:j=i
      · subst j; simp [radix,he]
      · simp [radix,hj]
    by_cases hi:i.val+1<K
    · rw [dite_eq_left hi,advanceFrom_capacity ⟨i.val+1,hi⟩]
      exact hr
    · simp [hi,hr]
  | cons x xs=>
    by_cases hj:j=i
    · subst j; simp [radix,he];omega
    · simp [radix,hj]
termination_by K-i.val
decreasing_by omega

theorem capacityFrom_congr_radix {K:ℕ} (i:Fin K) (L H L' H':Banks K)
    (h:∀j,radix L H j=radix L' H' j):
    capacityFrom i L H=capacityFrom i L' H' := by
  rw [capacityFrom,capacityFrom,h i]
  by_cases hi:i.val+1<K
  · rw [dite_eq_left hi,dite_eq_left hi,capacityFrom_congr_radix ⟨i.val+1,hi⟩ L H L' H' h]
  · simp [hi]
termination_by K-i.val
decreasing_by omega

theorem advanceFrom_rank {K:ℕ} (i:Fin K) (L H:Banks K) :
    let o:=advanceFrom i L H
    (o.1=true → rankFrom i o.2.1 o.2.2=0 ∧ rankFrom i L H+1=capacityFrom i L H) ∧
    (o.1=false → rankFrom i o.2.1 o.2.2=rankFrom i L H+1 ∧ rankFrom i L H+1<capacityFrom i L H) := by
  classical
  dsimp only
  rw [advanceFrom]
  cases he:H i with
  | nil=>
    let L':=Function.update L i []
    let H':=Function.update H i (L i).reverse
    have hL':L' i=[]:=by simp [L']
    have hrad:radix L H i=(L i).length+1:=by simp [radix,he]
    by_cases hi:i.val+1<K
    · rw [dite_eq_left hi]
      let j:Fin K:=⟨i.val+1,hi⟩
      let o:=advanceFrom j L' H'
      have hbefore:=advanceFrom_preserves_before j L' H' i (by dsimp [j];omega)
      have hrad' : radix o.2.1 o.2.2 i=radix L H i:=by rw [advanceFrom_capacity j L' H' i];simp [radix,L',H',he]
      have htail:=rankFrom_congr j L' H' L H (fun q hq=>by
        have hneq:q≠i:=by intro eq;subst q;dsimp [j] at hq;omega
        simp [L',H',hneq])
      have hind:=advanceFrom_rank j L' H'
      change (o.1=true → _) ∧ (o.1=false → _)
      constructor
      · intro ho
        obtain ⟨hr,hc⟩:=hind.1 ho
        rw [rankFrom,rankFrom,capacityFrom,dite_eq_left hi,dite_eq_left hi,dite_eq_left hi]
        change _ at hr hc
        rw [hbefore.1,hL',List.length_nil,hrad',hr,mul_zero,zero_add]
        refine ⟨rfl,?_⟩
        rw [←htail.1,←htail.2,←hc,hrad,Nat.mul_add,Nat.mul_one]
        omega
      · intro ho
        obtain ⟨hr,hc⟩:=hind.2 ho
        rw [rankFrom,rankFrom,capacityFrom,dite_eq_left hi,dite_eq_left hi,dite_eq_left hi]
        rw [hbefore.1,hL',List.length_nil,hrad',hr,zero_add]
        rw [←htail.1,←htail.2,hrad,Nat.mul_add,Nat.mul_one]
        refine ⟨by omega,?_⟩
        have hp : 0 < radix L H i := by unfold radix; omega
        have hh:=Nat.mul_lt_mul_of_pos_left hc hp
        rw [Nat.mul_add,Nat.mul_one] at hh
        rw [hrad] at hh
        omega
    · simp [hi]
      rw [rankFrom,rankFrom,capacityFrom,dite_eq_right hi,dite_eq_right hi,dite_eq_right hi]
      simp [hrad]
  | cons x xs=>
    let L':=Function.update L i (x::L i)
    let H':=Function.update H i xs
    have hrad : radix L' H' i=radix L H i:=by simp [radix,L',H',he];omega
    have hlen:(L' i).length=(L i).length+1:=by simp [L']
    simp only [Bool.false_eq_true, false_implies, true_and, true_implies]
    by_cases hi:i.val+1<K
    · let j:Fin K:=⟨i.val+1,hi⟩
      have ht:=rankFrom_congr j L' H' L H (fun q hq=>by
        have hneq:q≠i:=by intro eq;subst q;dsimp [j] at hq;omega
        simp [L',H',hneq])
      change rankFrom i L' H'=rankFrom i L H+1 ∧ rankFrom i L H+1<capacityFrom i L H
      rw [rankFrom,rankFrom,capacityFrom,dite_eq_left hi,dite_eq_left hi,dite_eq_left hi,hlen,hrad,ht.1]
      refine ⟨by dsimp [j]; omega,?_⟩
      have hr:=rankFrom_lt_capacity j L H
      have hh:=Nat.mul_le_mul_left (radix L H i) (show rankFrom j L H+1≤capacityFrom j L H by omega)
      rw [Nat.mul_add,Nat.mul_one] at hh
      have hlt:(L i).length+1<radix L H i:=by simp [radix,he]
      dsimp [j] at hh ⊢; omega
    · change rankFrom i L' H'=rankFrom i L H+1 ∧ rankFrom i L H+1<capacityFrom i L H
      rw [rankFrom,rankFrom,capacityFrom,dite_eq_right hi,dite_eq_right hi,dite_eq_right hi,hlen]
      simp [radix,he]
termination_by K-i.val
decreasing_by omega

end SharpSparseBases.Algorithm.Binary.LocalOdometer
