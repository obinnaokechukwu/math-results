module
public import SharpSparseBases.AlgorithmMachineLocalAddressLookup
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LocalAddressLookup
open Turing StackLinker CountedStackCompiler ConditionalTM2

theorem encoded_lookup_at {K:ℕ} (hK:0<K) (rad digit:Fin K→ℕ)
    (data:List Bool) (bit:Bool)
    (h:data[LocalDense.address (List.ofFn rad) (List.ofFn digit)]?=some bit):
    let addr:=LocalDense.address (List.ofFn rad) (List.ofFn digit)
    let b:=LocalAddressChain.ownerFrom ⟨0,hK⟩ false
    Ticks (TM2.step machine) (LocalAddressChain.priceFrom ⟨0,hK⟩ 0 rad digit+2*addr+11)
      (cfg (some (.address (.run ⟨0,hK⟩ false .outer))) none false 0 rad digit data [] [])
      (cfg none none b 0 rad digit data [] [bit]) := by
  dsimp only
  let i:Fin K:=⟨0,hK⟩
  let b:=LocalAddressChain.ownerFrom i false
  let addr:=LocalDense.address (List.ofFn rad) (List.ofFn digit)
  have h₁:=address_to_launch i false 0 rad digit data
  dsimp only at h₁
  rw [LocalAddressChain.from_zero_address] at h₁
  obtain ⟨pre,suf,hlen,hs⟩:=LocalDense.indexed_split data addr bit h
  have h₂:=ticks_one (launch_step b addr rad digit data)
  have h₃:=read_run b rad digit pre suf bit
  rw [hlen,←hs] at h₃
  have h₄:TM2.step machine (cfg (some .done) none b 0 rad digit data [] [bit])=
      some (cfg none none b 0 rad digit data [] [bit]):=rfl
  have ht:=ticks_join (ticks_join (ticks_join h₁ h₂) h₃) (ticks_one h₄)
  convert ht using 1 ; dsimp [i,addr] ; omega
end SharpSparseBases.Algorithm.Binary.LocalAddressLookup
