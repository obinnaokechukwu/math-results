module
public import SharpSparseBases.AlgorithmMachineAxisSelectedSource
public import SharpSparseBases.AlgorithmMachineAxisDenomProduct
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AxisDenomProduct
open SharpSparseBases.Algorithm AxisClearedWeights
open Turing ConditionalTM2

theorem encoded_source_common {d:ℕ} (fr:Fin (d+2)→Fraction) (u:ℕ)
    (hn:∀j,(fr j).numerator.toNat≤2^u) (hd:∀j,(fr j).denominator≤2^u):
    let w:=AxisSelectedWeight.sourceWidth d u
    let ds:=AxisSelectedWeight.ds fr
    ∃n≤3*(MultiplierProduct.wire w ds).length+4+ds.length*(20*w^2+21*w+9)+w+4,
      Ticks (TM2.step machine) n
        (cfg (some (.copy (.read false))) none (MultiplierProduct.wire w ds) [] (bits w 1).reverse [])
        (cfg none none (MultiplierProduct.wire w ds) [] [] (bits w (common fr))) :=by
  intro w ds
  have hw:0<w:=by dsimp [w,AxisSelectedWeight.sourceWidth];omega
  have h:=AxisSelectedWeight.sourceWidth_bounds fr u hn hd
  have hds:∀y∈ds,0<y ∧ y<2^w:=by
    intro y hy
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hy
    exact ⟨(fr i).positive,h.2.2.2 i⟩
  have he:ds.prod=common fr:=AxisSelectedWeight.ds_prod fr
  obtain ⟨n,hn',hr⟩:=encoded_product w ds hw hds (he.symm ▸ h.1)
  rw [he] at hr
  exact ⟨n,hn',hr⟩
end SharpSparseBases.Algorithm.Binary.AxisDenomProduct
