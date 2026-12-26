module
public import SharpSparseBases.AlgorithmMachineGridOccurrencePlan
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobs
open GridLocalPlan
universe u
variable {d a:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type u} {X Y:Type u}
  [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
variable (S:GridSupports Z b) (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S)

def fixedFor (s:GridSlot b):Option (Z s.1):=
  if S s=Finset.univ then none else some (base s).val

theorem support_fixedFor (h:FullOrSingleton S) (s:GridSlot b):
    S s=rankSupport (alphabet s.1) (fixedFor S base s):=by
  unfold fixedFor
  by_cases he:S s=Finset.univ
  · simp [he,rankSupport_none]
  · obtain ⟨z,hz⟩:∃z,S s={z}:=(h s).resolve_left he
    have hb:(base s).val=z:=Finset.mem_singleton.mp (hz ▸ (base s).property)
    rw [ite_eq_right he,rankSupport,hb,hz]

def sourceOccPlan (q:Job X Y b a) (h:FullOrSingleton S):OccPlan S q sizes where
  alphabet:=alphabet
  fixed:=fun j=>fixedFor S base (occurrence q j).val
  support:=fun j=>support_fixedFor S alphabet base h (occurrence q j).val

def decodeSupport (h:FullOrSingleton S) (s:GridSlot b):
    Fin (rankRadix (sizes s.1) (fixedFor S base s))≃↥(S s):=
  (rankSupportEquiv (alphabet s.1) (fixedFor S base s)).trans
    (Equiv.subtypeEquivRight (fun z=>by rw [support_fixedFor S alphabet base h s]))

include alphabet in
theorem support_radix_card (h:FullOrSingleton S) (s:GridSlot b):
    rankRadix (sizes s.1) (fixedFor S base s)=(S s).card:=by
  simpa using Fintype.card_congr (decodeSupport S alphabet base h s)

def encodeSupport (h:FullOrSingleton S) (s:GridSlot b):↥(S s)≃Fin (S s).card:=
  (decodeSupport S alphabet base h s).symm.trans (finCongr (support_radix_card S alphabet base h s))

theorem occurrence_ordinal {q:Job X Y b a} (h:FullOrSingleton S)
    (x:∀j,Fin (occRadix (sourceOccPlan S alphabet base q h) j)) (i:Fin (arity q*d)):
    ordinalValues q (encodeSupport S alphabet base h) (occEquiv (sourceOccPlan S alphabet base q h) x) i=(x i).val:=by
  let p:=sourceOccPlan S alphabet base q h
  let j:Occ q:=finProdFinEquiv.symm i
  let s:GridSlot b:=(occurrence q j).val
  have he:occEquiv p x j=decodeSupport S alphabet base h s (x i):=by
    apply Subtype.ext
    rw [occEquiv_eval,occDecode_value]
    rfl
  unfold ordinalValues
  change (encodeSupport S alphabet base h s (occEquiv p x j)).val=_
  rw [he]
  unfold encodeSupport
  let xi:Fin (rankRadix (sizes s.1) (fixedFor S base s)):=x i
  change ((finCongr (support_radix_card S alphabet base h s)) ((decodeSupport S alphabet base h s).symm ((decodeSupport S alphabet base h s) xi))).val=xi.val
  rw [Equiv.symm_apply_apply]
  rfl

end SharpSparseBases.Algorithm.Binary.GridJobs
