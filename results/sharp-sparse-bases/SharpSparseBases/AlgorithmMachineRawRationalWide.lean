module
public import SharpSparseBases.AlgorithmMachineAxisClearLoop
public import SharpSparseBases.AlgorithmMachineAxisDenomSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
open SharpSparseBases.Algorithm AxisClearedWeights Turing ConditionalTM2
namespace AxisClearLoop
theorem encoded_source_clear_wide {d:ℕ} (fr:Fin (d+2)→Fraction) (w:ℕ)
    (hn:∀j,0≤(fr j).numerator) (hnum:∀j,(fr j).numerator.toNat<2^w)
    (hden:∀j,(fr j).denominator<2^w) (hC:∀j,cleared fr j<2^w):
    let ds:=MultiplierProduct.wire w (AxisSelectedWeight.ds fr)
    let num:=fun i=>bits w (fr i).numerator.toNat
    let out:=fun i=>bits w (cleared fr i)
    ∃n≤(d+2)*axisPrice (d+2) w ds.length+1,Ticks (TM2.step machine) n
      (cfg (some (.run (0:Fin (d+2)) (.seed 0))) none num (fun _=>[]) ds)
      (cfg none none num out ds):=by
  intro ds num out
  have h:∀j:Fin (d+2),∃n≤axisPrice (d+2) w ds.length,Ticks (TM2.step (AxisSelectedWeight.machine j)) n
      (AxisSelectedWeight.cfg (some (.seed ⟨0,by omega⟩)) none (num j) ds [] [] [] [])
      (AxisSelectedWeight.cfg none none (num j) ds [] [] [] (out j)):=by
    intro j
    obtain ⟨n,hn',hr⟩:=AxisSelectedWeight.encoded_source_axis fr j w (hn j) (hnum j) hden (hC j)
    refine ⟨n,?_,hr⟩
    have hp: (AxisSelectedWeight.pre fr j).length≤d+2:=by rw [AxisSelectedWeight.pre_length];omega
    have hlen:(AxisSelectedWeight.pre fr j++AxisSelectedWeight.post fr j).length≤d+2:=by
      have he:=congrArg List.length (AxisSelectedWeight.ds_split fr j)
      simp [AxisSelectedWeight.ds] at he
      simp only [List.length_append]
      omega
    have Hmul:=Nat.mul_le_mul_right (20*w^2+21*w+9) hlen
    unfold axisPrice
    change _≤_ at hn'
    dsimp [ds] at hn' ⊢
    omega
  obtain ⟨n,hn',hr⟩:=source_loop (0:Fin (d+2)) num out ds (axisPrice (d+2) w ds.length) h
  have hstage:stage 0 out=(fun _=>[] ):=by funext i;simp [stage]
  rw [show (0:Fin (d+2)).val=0 from rfl,hstage] at hr
  exact ⟨n,by simpa using hn',hr⟩

end AxisClearLoop
namespace AxisDenomProduct
theorem encoded_source_common_wide {d:ℕ} (fr:Fin (d+2)→Fraction) (w:ℕ)
    (hw:0<w) (hden:∀j,(fr j).denominator<2^w) (hD:common fr<2^w):
    let ds:=AxisSelectedWeight.ds fr
    ∃n≤3*(MultiplierProduct.wire w ds).length+4+ds.length*(20*w^2+21*w+9)+w+4,
      Ticks (TM2.step machine) n
        (cfg (some (.copy (.read false))) none (MultiplierProduct.wire w ds) [] (bits w 1).reverse [])
        (cfg none none (MultiplierProduct.wire w ds) [] [] (bits w (common fr))) :=by
  intro ds
  have hds:∀y∈ds,0<y ∧ y<2^w:=by
    intro y hy
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hy
    exact ⟨(fr i).positive,hden i⟩
  have he:ds.prod=common fr:=AxisSelectedWeight.ds_prod fr
  obtain ⟨n,hn',hr⟩:=encoded_product w ds hw hds (he.symm ▸ hD)
  rw [he] at hr
  exact ⟨n,hn',hr⟩
end AxisDenomProduct
end SharpSparseBases.Algorithm.Binary
