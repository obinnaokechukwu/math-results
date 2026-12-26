module
public import SharpSparseBases.AlgorithmMachineDescriptorCandidateCycleSource
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorCandidateRearm
open DescriptorFamilies
theorem frame_congr {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (k common:ℕ) (J:ℤ) (oldFull full:List (ColumnToken B N)) (V oldIdx idx:ℕ)
    (oldWire:List Bool) (hl:oldFull.length=full.length)
    (h h':DescriptorRankStream.Bank 1→List Bool) (p p':DescriptorRankStream.Bank 3→List Bool) (q q':DescriptorRankStream.Bank 5→List Bool)
    (b:GBank) (hb:keep b=true):
    state I marks y c k common J oldFull V oldIdx oldWire h p q b=
      state I marks y c k common J full V idx [false] h' p' q' b:=by
  cases b with
  | dim _ | pairCap | pairQuery=>rfl
  | base b=>
    have hp:DescriptorFamilyLayout.Bank.base b≠prefixBank:=by intro e;rw [e] at hb;contradiction
    have hi:DescriptorFamilyLayout.Bank.base b≠indexBank:=by intro e;rw [e] at hb;contradiction
    have hw:DescriptorFamilyLayout.Bank.base b≠jobBank:=by intro e;rw [e] at hb;contradiction
    exact exact_ready_base I marks y c k common J oldFull full V oldIdx idx oldWire hl b hp hi hw
  | _=>contradiction
end SharpSparseBases.Algorithm.Binary.DescriptorCandidateRearm
