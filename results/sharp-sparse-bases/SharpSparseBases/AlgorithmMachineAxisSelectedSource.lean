module
public import SharpSparseBases.AlgorithmMachineAxisSelectedWeight
public import SharpSparseBases.AlgorithmMachineAxisClearedWeights
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AxisSelectedWeight
open SharpSparseBases.Algorithm
open AxisClearedWeights
open Turing ConditionalTM2
open scoped BigOperators
variable {d:ℕ}

def ds (fr:Fin (d+2)→Fraction):List ℕ:=List.ofFn fun j=>(fr j).denominator
def pre (fr:Fin (d+2)→Fraction) (i:Fin (d+2)):List ℕ:=(ds fr).take i.val
def post (fr:Fin (d+2)→Fraction) (i:Fin (d+2)):List ℕ:=(ds fr).drop (i.val+1)

theorem ds_split (fr:Fin (d+2)→Fraction) (i:Fin (d+2)):
    ds fr=pre fr i++(fr i).denominator::post fr i:=by
  have hi:i.val<(ds fr).length:=by simp only [ds,List.length_ofFn];exact i.isLt
  calc ds fr=(ds fr).take i.val++(ds fr).drop i.val:=(List.take_append_drop _ _).symm
       _=pre fr i++(fr i).denominator::post fr i:=by
         rw [List.drop_eq_getElem_cons hi]
         have H:(ds fr)[i.val]=(fr i).denominator:=by
           have H':(List.ofFn fun j=>(fr j).denominator)[i.val]'(by simp only [List.length_ofFn];exact i.isLt)=(fr i).denominator:=by rw [List.getElem_ofFn]
           exact H'
         rw [H]
         rfl

theorem pre_length (fr:Fin (d+2)→Fraction) (i:Fin (d+2)):(pre fr i).length=i.val:=by
  simp [pre,ds]

theorem ds_prod (fr:Fin (d+2)→Fraction):(ds fr).prod=common fr:=by
  exact List.prod_ofFn

theorem other_pos (fr:Fin (d+2)→Fraction) (i:Fin (d+2)):
    ∀y∈pre fr i++post fr i,0<y:=by
  intro y hy
  have h:y∈ds fr:=by
    rw [ds_split fr i]
    rw [List.mem_append] at hy ⊢
    exact hy.imp id (fun h=>List.mem_cons_of_mem _ h)
  obtain ⟨j,rfl⟩:=List.mem_ofFn.mp h
  exact (fr j).positive

theorem actual_magnitude_eq (fr:Fin (d+2)→Fraction) (i:Fin (d+2)) (hn:0≤(fr i).numerator):
    (fr i).numerator.toNat*(pre fr i++post fr i).prod=cleared fr i:=by
  let P:=(pre fr i++post fr i).prod
  have hprod:(fr i).denominator*P=common fr:=by
    rw [←ds_prod,ds_split,List.prod_append,List.prod_cons]
    unfold P
    rw [List.prod_append]
    ring
  have hp:0<P:=by unfold P;apply List.prod_pos;exact other_pos fr i
  have hex:(((fr i).numerator.toNat*P:ℕ):ℚ)/(common fr:ℚ)=(fr i).value:=by
    rw [←hprod,TrialBest.fraction_value_nat _ hn]
    push_cast
    rw [mul_div_mul_right _ _ (by exact_mod_cast hp.ne')]
  have hcleared:=cleared_exact fr i hn
  have hc:0<(common fr:ℚ):=by exact_mod_cast common_pos fr
  have H:(((fr i).numerator.toNat*P:ℕ):ℚ)=(cleared fr i:ℚ):=
    by
      have h:=hex.trans hcleared.symm
      field_simp at h
      exact h
  exact_mod_cast H

theorem encoded_source_axis (fr:Fin (d+2)→Fraction) (i:Fin (d+2)) (w:ℕ)
    (hn:0≤(fr i).numerator)
    (hx:(fr i).numerator.toNat<2^w) (hd:∀j,(fr j).denominator<2^w)
    (hprod:cleared fr i<2^w):
    let x:=(fr i).numerator.toNat
    let a:=pre fr i
    let b:=post fr i
    ∃n≤ i.val+1+(2*w+3)+(3*(MultiplierProduct.wire w (ds fr)).length+a.length+5+
      (a++b).length*(20*w^2+21*w+9)+2*w+7)+(w+2)+1,
      Ticks (TM2.step (machine i)) n
        (cfg (some (.seed ⟨0,by omega⟩)) none (bits w x) (MultiplierProduct.wire w (ds fr)) [] [] [] [])
        (cfg none none (bits w x) (MultiplierProduct.wire w (ds fr)) [] [] [] (bits w (cleared fr i))) :=by
  intro x a b
  have he:x*(a++b).prod=cleared fr i:=actual_magnitude_eq fr i hn
  have hother:∀y∈a++b,0<y ∧ y<2^w:=by
    intro y hy
    refine ⟨other_pos fr i y hy,?_⟩
    have h:y∈ds fr:=by
      rw [ds_split fr i]
      rw [List.mem_append] at hy ⊢
      exact hy.imp id (fun h=>List.mem_cons_of_mem _ h)
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp h
    exact hd j
  obtain ⟨n,hn',h⟩:=encoded_axis i w x (fr i).denominator a b (pre_length fr i) hx hother (he.symm ▸ hprod)
  rw [he,←ds_split fr i] at h
  rw [←ds_split fr i] at hn'
  exact ⟨n,hn',h⟩


def sourceWidth (d u:ℕ):ℕ:=(d+2)*u+1

theorem sourceWidth_bounds (fr:Fin (d+2)→Fraction) (u:ℕ)
    (hn:∀j,(fr j).numerator.toNat≤2^u) (hd:∀j,(fr j).denominator≤2^u):
    common fr<2^sourceWidth d u ∧
      (∀i,cleared fr i<2^sourceWidth d u) ∧
      (∀i,(fr i).numerator.toNat<2^sourceWidth d u) ∧
      (∀i,(fr i).denominator<2^sourceWidth d u):=by
  have hmul:=Nat.mul_le_mul_right u (show 1≤d+2 by omega)
  simp only [Nat.one_mul] at hmul
  have hbase:2^u<2^sourceWidth d u:=Nat.pow_lt_pow_right (by decide) (by unfold sourceWidth;omega)
  have hcommon:common fr≤2^((d+2)*u):=by
    unfold common
    calc _≤∏ _i:Fin (d+2),2^u:=Finset.prod_le_prod (fun j _=>hd j)
         _=2^((d+2)*u):=by simp [←pow_mul,Nat.mul_comm]
  have hclear (i:Fin (d+2)):cleared fr i≤2^((d+2)*u):=by
    unfold cleared
    calc _≤2^u*(∏ _j∈Finset.univ.erase i,2^u):=
      Nat.mul_le_mul (hn i) (Finset.prod_le_prod (fun j _=>hd j))
    _=2^((d+2)*u):=by
      rw [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
      rw [←pow_mul,←pow_add]
      congr 1
      rw [show d+2-1=d+1 by omega]
      ring
  have hgt:2^((d+2)*u)<2^sourceWidth d u:=Nat.pow_lt_pow_right (by decide) (by unfold sourceWidth;omega)
  exact ⟨hcommon.trans_lt hgt,fun i=>(hclear i).trans_lt hgt,fun i=>(hn i).trans_lt hbase,fun i=>(hd i).trans_lt hbase⟩

end SharpSparseBases.Algorithm.Binary.AxisSelectedWeight
