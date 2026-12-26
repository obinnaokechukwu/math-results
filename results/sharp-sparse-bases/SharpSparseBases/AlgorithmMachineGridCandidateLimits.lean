module
public import SharpSparseBases.AlgorithmMachineGridCandidateScoreSource
public import SharpSparseBases.AlgorithmMachineGridCandidateCompareFit
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridCandidateMaster
open GridJobs GridOnline GridJobIteration GridSourceMaster GridDynamicOwners
structure Limits {d:ℕ} (b sizes:Fin d→ℕ) (R N a:ℕ) where
  U:ℕ
  w:ℕ
  B:ℕ
  RT:ℕ
  p:ℕ
  c:ℕ
  ha:0<a
  hr:∀i,0<blockRadix b R N 1 1 i
  hw:∀i,0<blockRadix b R N 1 2 i
  hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i
  hU:0<U
  hsize:∀i,sizes i≤U
  hspos:∀i,0<sizes i
  hslots:∀i,b i≤U
  hR:R≤U
  hN:N≤U
  hrad:∀i j,stageRadix b R N a i j≤U
  hwidth:U^(2*(a+1)*d)<2^w
  hB:B<2^w
  hRT:RT<2^w
  h1:1<2^w
  hBc:B≤2^c
  hRTc:RT≤2^c
  hUp:U≤2^p
  hscore:scoreWidth (allJobs b R N a hr hw hc).length (p*(2*(a+1)*d)+c)+1≤w
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
omit [∀i,DecidableEq (Z i)] in
theorem Limits.card_bound (L:Limits b sizes R N a) (alphabet:∀i,Z i≃Fin (sizes i)) (S:GridSupports Z b) (s:GridSlot b):
    (S s).card≤L.U:=by
  have he:Fintype.card (Z s.1)=sizes s.1:=by simpa using Fintype.card_congr (alphabet s.1)
  exact (Finset.card_le_univ _).trans (he.le.trans (L.hsize s.1))
omit [∀i,DecidableEq (Z i)] in
theorem Limits.card_pow (L:Limits b sizes R N a) (alphabet:∀i,Z i≃Fin (sizes i)) (S:GridSupports Z b) (s:GridSlot b):
    (S s).card≤2^L.p:=(L.card_bound alphabet S s).trans L.hUp
noncomputable def Limits.sourceState (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (S:GridSupports Z b) (base:SupportAssignment S):State:=
  prefixState F S base L.B L.RT L.hr L.hw L.hc (d+2)
def Limits.parity (_L:Limits b sizes R N a):Bool:=prefixParity (cap b R N a) (d+2)
theorem Limits.score_bound (L:Limits b sizes R N a):
    scoreWidth (allJobs b R N a L.hr L.hw L.hc).length (L.p*(2*(a+1)*d)+L.c)≤L.w:=by have h:=L.hscore;omega
theorem Limits.cross_fit (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (S T:GridSupports Z b) (alphabet:∀i,Z i≃Fin (sizes i)) (baseS:SupportAssignment S) (baseT:SupportAssignment T):
    (L.sourceState F S baseS).pos+(L.sourceState F T baseT).neg<2^L.w ∧
    (L.sourceState F T baseT).pos+(L.sourceState F S baseS).neg<2^L.w:=
  source_cross_fit F S T baseS baseT L.B L.RT L.p L.c L.w L.hr L.hw L.hc L.hBc L.hRTc (L.card_pow alphabet S) (L.card_pow alphabet T) L.hscore
omit [∀i,Fintype (Z i)] in
theorem Limits.compare_source (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (S T:GridSupports Z b) (baseS:SupportAssignment S) (baseT:SupportAssignment T)
    (h:∀s,(S s).card=(T s).card):
    ((L.sourceState F S baseS).pos+(L.sourceState F T baseT).neg≤(L.sourceState F T baseT).pos+(L.sourceState F S baseS).neg)
      ↔gridEvaluate F S baseS a L.B L.RT≤gridEvaluate F T baseT a L.B L.RT:=by
  unfold Limits.sourceState
  rw [prefixState_final,prefixState_final]
  exact (raw_fold_compare F S T baseS baseT h L.B L.RT (allJobs b R N a L.hr L.hw L.hc) (allJobs_perm L.hr L.hw L.hc)).symm
end SharpSparseBases.Algorithm.Binary.GridCandidateMaster
