module
public import SharpSparseBases.AlgorithmMachineCompactWeightedHost
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactWeightedHost
open Turing Turing.TM2to1 StackLinker CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
open CompactIngressClock
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
deriving instance Fintype for Bank
deriving instance Fintype for Phase
instance (d L:ℕ):Inhabited (Phase d L):=⟨.done⟩
instance phaseDecEq (d L:ℕ):DecidableEq (Phase d L):=Classical.decEq _
theorem stmt_support {d L:ℕ} (q:Stmt d L):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ h₁ h₂=>exact ⟨h₁,h₂⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (d:ℕ):∃ S,TM1.Supports (tr (machine d (L d))) S:=by
  have h:TM2.Supports (machine d (L d)) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
def callMax (d L:ℕ):ℕ:=Finset.univ.sup (fun q:Phase d L=>stackCalls (machine d L q))
theorem calls_bound (d L:ℕ) (q:Phase d L):stackCalls (machine d L q)≤callMax d L:=
  Finset.le_sup (f:=fun q:Phase d L=>stackCalls (machine d L q)) (Finset.mem_univ q)
theorem initialBound (d L:ℕ) (raw:List Bool):Bounded (initial d L raw).stk raw.length:=by
  intro k
  cases k with
  | host _=>exact Nat.zero_le _
  | ingress k=>cases k with
    | pad _=>exact Nat.zero_le _
    | compute k=>cases k <;> first | exact Nat.zero_le _ | exact le_rfl
def tapeClock (d S:ℕ):ℕ:=
  let T:=totalClock d S
  let B:=callMax d (L d)
  T*(1+B*(2*(S+T*B)+3))
theorem tapeClock_poly (d:ℕ):BoundedPoly (tapeClock d):=by
  unfold tapeClock
  dsimp only
  exact mul_poly (totalClock_poly d) (add_poly (const_poly 1)
    (mul_poly (const_poly (callMax d (L d))) (add_poly
      (mul_poly (const_poly 2) (add_poly id_poly (mul_poly (totalClock_poly d) (const_poly (callMax d (L d))))))
      (const_poly 3))))
theorem ordinary_run (d:ℕ) (raw:List Bool) (z:Cfg d (L d)) (t:ℕ)
    (ht:t≤totalClock d raw.length)
    (h:Ticks (TM2.step (machine d (L d))) t (initial d (L d) raw) z):
    ∃ out:TapeCfg Alphabet (Phase d (L d)) (Option Bool),∃ n≤tapeClock d raw.length,
      TrCfg z out ∧ Ticks (TM1.step (tr (machine d (L d)))) n (packedTape raw.length (initial d (L d) raw)) out:=by
  have hb:=initialBound d (L d) raw
  obtain ⟨out,n,hn,hr,he⟩:=translate_run (machine d (L d)) h (packedTape_related _ _ hb) raw.length
    (callMax d (L d)) hb (calls_bound d (L d))
  refine ⟨out,n,hn.trans ?_,hr,he⟩
  unfold tapeClock
  dsimp only
  gcongr
end
end SharpSparseBases.Algorithm.Binary.CompactWeightedHost
