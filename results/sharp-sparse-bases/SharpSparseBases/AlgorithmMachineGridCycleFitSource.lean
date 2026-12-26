module
public import SharpSparseBases.AlgorithmMachineGridRawAllSource
public import SharpSparseBases.AlgorithmMachineGridOnlineRawWidth
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobIteration
open GridJobs GridOnline
variable {d a R N:ℕ} {b:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)]

omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem cycleFits_prefix (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT p c U w:ℕ) (hU:0<U) (hw:U^(2*(a+1)*d)<2^w) (hs:∀s,(S s).card≤U)
    (hB:B≤2^c) (hRT:RT≤2^c) (hp:∀s,(S s).card≤2^p)
    (qs:List (Job (Fin R) (Fin N) b a)) (J:ℕ) (hJ:qs.length≤J) (k:ℕ) (hk:k<qs.length)
    (hwidth:scoreWidth J (p*(2*(a+1)*d)+c)≤w):
    CycleFits F S base qs[k] B RT w (((qs.take k).map (rawAtom F S base B RT)).foldl step zero):=by
  obtain ⟨hD,hP,hN,hn,hd,ht,hD',hP',hN'⟩:=raw_source_next_words F S base B RT p c hB hRT hp qs J hJ k hk
  have hden:=den_bound S qs[k] U hU hs
  have hnum: num F S base qs[k]≤U^(2*(a+1)*d):=(num_le_den F S base qs[k]).trans hden
  have hw':2^(scoreWidth J (p*(2*(a+1)*d)+c))≤2^w:=Nat.pow_le_pow_right (by decide) hwidth
  exact ⟨hnum.trans_lt hw,hden.trans_lt hw,hD.trans_le hw',hP.trans_le hw',hN.trans_le hw',
    hn.trans_le hw',hd.trans_le hw',ht.trans_le hw',hD'.trans_le hw',hP'.trans_le hw',hN'.trans_le hw'⟩
end SharpSparseBases.Algorithm.Binary.GridJobIteration
