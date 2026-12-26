module
public import SharpSparseBases.AlgorithmMachineGridPrepChoose
public import SharpSparseBases.AlgorithmMachineGridGlobalCycleFits
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridPrep
open GridJobs GridSourceMaster GridCandidateMaster GridOnline GridJobIteration
theorem stage_positive {d:ℕ} (b:Fin d→ℕ) (R N a:ℕ) (hR:0<R) (hN:0<N) (hb:∀i,0<b i)
    (i:Fin (d+2)) (j:Fin (stageM d a i)):0<stageRadix b R N a i j:=by
  rw [←stageInput_exact]
  cases stageInput d a i j <;> simp [radixValue,hR,hN,hb]
theorem stage_upper {d:ℕ} (b:Fin d→ℕ) (R N a U:ℕ) (hR:R≤U) (hN:N≤U) (hb:∀i,b i≤U)
    (i:Fin (d+2)) (j:Fin (stageM d a i)):stageRadix b R N a i j≤U:=by
  rw [←stageInput_exact]
  cases stageInput d a i j <;> simp [radixValue,hR,hN,hb]
theorem width_headroom (d a S:ℕ):
    let U:=rawGridBound d S
    let p:=U^(a+2)
    p*(2*(a+1)*d)+p+2≤gridRawWord d a S:=by
  intro U p
  have hL:p*(2*(a+1)*d)+p=gridLocalWidth d a U:=by unfold p gridLocalWidth;ring
  rw [hL];unfold gridRawWord scoreWidth
  have h:=Nat.le_mul_of_pos_left (gridLocalWidth d a (rawGridBound d S)) (show 0<gridJobMajorant d a (rawGridBound d S)+1 by omega)
  dsimp [U];omega
theorem source_width_fit (d a S w:ℕ) (hw:gridRawWord d a S≤w):
    let U:=rawGridBound d S
    let p:=U^(a+2)
    U≤2^p ∧ U^(2*(a+1)*d)<2^w ∧ p<2^w ∧ 1<2^w :=by
  intro U p
  have hU:=rawGridBound_pos d S
  have hp:U≤p:=by
    calc U=U^1:=by simp
         _≤p:=Nat.pow_le_pow_right hU (by omega)
  have hUp:U≤2^p:=hp.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have hh:=width_headroom d a S
  change p*(2*(a+1)*d)+p+2≤gridRawWord d a S at hh
  refine ⟨hUp,?_,?_,?_⟩
  · calc U^(2*(a+1)*d)≤(2^p)^(2*(a+1)*d):=Nat.pow_le_pow_left hUp _
         _=2^(p*(2*(a+1)*d)):=by rw [←pow_mul]
         _<2^w:=Nat.pow_lt_pow_right (by decide) (by omega)
  · exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (show p≤w by omega))
  · exact Nat.pow_lt_pow_right (by decide) (show 0<w by omega)
noncomputable def sourceLimits {d:ℕ} (b sizes:Fin d→ℕ) (R N a S w B RT:ℕ)
    (ha:0<a) (hR:0<R) (hN:0<N) (hb:∀i,0<b i) (hsize:∀i,0<sizes i)
    (hRU:R≤rawGridBound d S) (hNU:N≤rawGridBound d S)
    (hbU:∀i,b i≤rawGridBound d S) (hsizeU:∀i,sizes i≤rawGridBound d S)
    (hT:(∏ i,b i)≤rawGridBound d S) (hB:B≤(rawGridBound d S)^(a+2))
    (hRT:RT≤(rawGridBound d S)^(a+2)) (hwidth:gridRawWord d a S≤w):Limits b sizes R N a:=by
  let U:=rawGridBound d S
  let p:=U^(a+2)
  have hp:∀i j,0<stageRadix b R N a i j:=stage_positive b R N a hR hN hb
  have hr:∀j,0<blockRadix b R N 1 1 j:=hp 0
  have hw:∀j,0<blockRadix b R N 1 2 j:=hp (0:Fin (d+1)).succ
  have hc:∀j,0<rankedBlockRadix (crossRadix b N) R 2 a j:=by
    intro j
    rw [←crossBlockInput_exact] 
    cases crossBlockInput d a j <;> simp [radixValue,hR,hN,hb]
  obtain ⟨hUp,hpow,hp2w,h1⟩:=source_width_fit d a S w hwidth
  refine ⟨U,w,B,RT,p,p,ha,hr,hw,hc,rawGridBound_pos d S,hsizeU,hsize,hbU,hRU,hNU,
    stage_upper b R N a U hRU hNU hbU,hpow,hB.trans_lt hp2w,hRT.trans_lt hp2w,h1,
    hB.trans (Nat.le_of_lt Nat.lt_two_pow_self),hRT.trans (Nat.le_of_lt Nat.lt_two_pow_self),hUp,?_⟩
  have hj:=allJobs_majorant (b:=b) (R:=R) (N:=N) (a:=a) hr hw hc U (rawGridBound_pos d S) hRU hNU hT
  have hL:p*(2*(a+1)*d)+p=gridLocalWidth d a U:=by unfold p gridLocalWidth;ring
  rw [hL]
  have he:=scoreWidth_mono hj (Nat.le_refl (gridLocalWidth d a U))
  change scoreWidth _ _≤scoreWidth (gridJobMajorant d a (rawGridBound d S)) (gridLocalWidth d a (rawGridBound d S)) at he
  unfold gridRawWord at hwidth
  omega
end SharpSparseBases.Algorithm.Binary.GridPrep
