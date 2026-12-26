module
public import SharpSparseBases.AlgorithmMachineGridIterationClock
public import SharpSparseBases.AlgorithmMachineGridAllJobs
public import SharpSparseBases.AlgorithmMachineGridRawWidth
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobIteration
open GridJobs GridOnline LocalOdometer
variable {d a R N:ℕ} {b:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
omit [∀i,Fintype (Z i)] in
theorem cycleFits_append_prefix (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT p c U w:ℕ) (hU:0<U) (hw:U^(2*(a+1)*d)<2^w) (hs:∀s,(S s).card≤U)
    (hB:B≤2^c) (hRT:RT≤2^c) (hp:∀s,(S s).card≤2^p)
    (pre seg:List (Job (Fin R) (Fin N) b a)) (J:ℕ) (hJ:pre.length+seg.length≤J) (k:ℕ) (hk:k<seg.length)
    (hwidth:scoreWidth J (p*(2*(a+1)*d)+c)≤w):
    CycleFits F S base seg[k] B RT w (((seg.take k).map (rawAtom F S base B RT)).foldl step
      ((pre.map (rawAtom F S base B RT)).foldl step zero)):=by
  have hl:(pre++seg).length≤J:=by simpa using hJ
  have hi:pre.length+k<(pre++seg).length:=by simp;omega
  have H:=cycleFits_prefix F S base B RT p c U w hU hw hs hB hRT hp (pre++seg) J hl (pre.length+k) hi hwidth
  have hg:(pre++seg)[pre.length+k]'hi=seg[k] :=by
    simpa only [Nat.add_sub_cancel_left] using (List.getElem_append_right (as:=pre) (bs:=seg) (i:=pre.length+k) (by omega) (h₂:=hi))
  have ht:(pre++seg).take (pre.length+k)=pre++seg.take k:=by
    rw [List.take_append,List.take_of_length_le (by omega :pre.length≤pre.length+k),Nat.add_sub_cancel_left]
  rw [hg,ht,List.map_append,List.foldl_append] at H
  exact H

def totalJobP (d a U:ℕ):ℕ:=U^(1+1*(d+1))+U^(1+2*(d+1))+d*U^(2+a*(d+(d+1)))
omit [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] in
theorem allJobs_length_bound
    (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i)
    (U:ℕ) (hR:∀i,blockRadix b R N 1 1 i≤U) (hW:∀i,blockRadix b R N 1 2 i≤U)
    (hC:∀i,rankedBlockRadix (crossRadix b N) R 2 a i≤U):
    (allJobs b R N a hr hw hc).length≤totalJobP d a U:=by
  have h1: (rawJobs b R N a hr).length≤U^(1+1*(d+1)):=by
    rw [rawJobs_length];exact odometer_capacity_bound _ hr U hR
  have h2: (withinJobs b R N a hw).length≤U^(1+2*(d+1)):=by
    rw [withinJobs_length];exact odometer_capacity_bound _ hw U hW
  have h3:∀ axis:Fin d,(crossJobs b R N a axis hc).length≤U^(2+a*(d+(d+1))):=by
    intro axis;rw [crossJobs_length];exact odometer_capacity_bound _ hc U hC
  have hf:((List.ofFn (fun i:Fin d=>i)).flatMap (fun axis=>crossJobs b R N a axis hc)).length≤d*U^(2+a*(d+(d+1))):=by
    rw [List.length_flatMap,List.map_ofFn]
    have hh:∀ i:Fin d,(crossJobs b R N a i hc).length=
        capacity (initialState (rankedBlockRadix (crossRadix b N) R 2 a)):=fun i=>crossJobs_length i hc
    have he:(fun i:Fin d=>(crossJobs b R N a i hc).length) = (fun _=>capacity (initialState (rankedBlockRadix (crossRadix b N) R 2 a))):=funext hh
    rw [he]
    change (List.ofFn (fun _:Fin d=>capacity (initialState (rankedBlockRadix (crossRadix b N) R 2 a)))).sum≤_
    rw [List.ofFn_const,List.sum_replicate]
    exact Nat.mul_le_mul_left _ (odometer_capacity_bound _ hc U hC)
  unfold allJobs totalJobP
  simp only [List.length_append]
  omega
theorem allJobs_length_exact
    (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i):
    (allJobs b R N a hr hw hc).length=Fintype.card (Job (Fin R) (Fin N) b a):=by
  simpa using (allJobs_perm hr hw hc).length_eq
theorem allJobs_majorant
    (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i)
    (U:ℕ) (hU:0<U) (hR:R≤U) (hN:N≤U) (hT:(∏ i,b i)≤U):
    (allJobs b R N a hr hw hc).length≤gridJobMajorant d a U:=by
  rw [allJobs_length_exact hr hw hc,job_card]
  apply bound_job_card _ _ _ _ _ _ hU
  · simpa using hR
  · simpa using hN
  · simpa [GridIndex,Fintype.card_pi] using hT
theorem global_width_scalar
    (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i)
    (rawSize:ℕ) (hR:R≤rawGridBound d rawSize) (hN:N≤rawGridBound d rawSize) (hT:(∏ i,b i)≤rawGridBound d rawSize):
    let U:=rawGridBound d rawSize
    let p:=U^(a+2)
    scoreWidth (allJobs b R N a hr hw hc).length (p*(2*(a+1)*d)+p)≤gridRawWord d a rawSize:=by
  intro U p
  have hu:0<U:=rawGridBound_pos d rawSize
  have hJ:=allJobs_majorant hr hw hc U hu hR hN hT
  have hL:p*(2*(a+1)*d)+p=gridLocalWidth d a U:=by unfold p gridLocalWidth;ring
  rw [hL]
  exact (scoreWidth_mono hJ (Nat.le_refl _)).trans (by unfold gridRawWord;exact Nat.le_add_right _ _)
omit [∀i,Fintype (Z i)] in
theorem within_fits_pre (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT p c U w:ℕ) (hU:0<U) (hw:U^(2*(a+1)*d)<2^w) (hs:∀j,(S j).card≤U)
    (hB:B≤2^c) (hRT:RT≤2^c) (hp:∀j,(S j).card≤2^p)
    (pre:List (Job (Fin R) (Fin N) b a)) (hr:∀i,0<blockRadix b R N 1 2 i)
    (J:ℕ) (hJ:pre.length+(withinJobs b R N a hr).length≤J)
    (hwidth:scoreWidth J (p*(2*(a+1)*d)+c)≤w)
    (i:Fin (capacity (initialState (blockRadix b R N 1 2)))):
    let q:Job (Fin R) (Fin N) b a:=.inr (.inl (withinCursor b R N hr i))
    CycleFits F S base q B RT w (withinState (a:=a) F S base B RT hr ((pre.map (rawAtom F S base B RT)).foldl step zero) i.val):=by
  intro q
  have hi:i.val<(withinJobs b R N a hr).length:=by simp [withinJobs]
  have hq:(withinJobs b R N a hr)[i.val]'hi=q:=by simp [withinJobs,q]
  have hh:=cycleFits_append_prefix F S base B RT p c U w hU hw hs hB hRT hp pre (withinJobs b R N a hr) J hJ i.val hi hwidth
  rw [hq] at hh
  exact hh
omit [∀i,Fintype (Z i)] in
theorem cross_fits_pre (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT p c U w:ℕ) (hU:0<U) (hw:U^(2*(a+1)*d)<2^w) (hs:∀j,(S j).card≤U)
    (hB:B≤2^c) (hRT:RT≤2^c) (hp:∀j,(S j).card≤2^p)
    (pre:List (Job (Fin R) (Fin N) b a)) (axis:Fin d) (hr:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i)
    (J:ℕ) (hJ:pre.length+(crossJobs b R N a axis hr).length≤J)
    (hwidth:scoreWidth J (p*(2*(a+1)*d)+c)≤w)
    (i:Fin (capacity (initialState (rankedBlockRadix (crossRadix b N) R 2 a)))):
    let z:=crossCursor b R N a hr i
    let q:Job (Fin R) (Fin N) b a:=.inr (.inr (z.1,z.2.1,axis,z.2.2))
    CycleFits F S base q B RT w (crossState (a:=a) F S base B RT axis hr ((pre.map (rawAtom F S base B RT)).foldl step zero) i.val):=by
  intro z q
  have hi:i.val<(crossJobs b R N a axis hr).length:=by simp [crossJobs]
  have hq:(crossJobs b R N a axis hr)[i.val]'hi=q:=by simp [crossJobs,q,z]
  have hh:=cycleFits_append_prefix F S base B RT p c U w hU hw hs hB hRT hp pre (crossJobs b R N a axis hr) J hJ i.val hi hwidth
  rw [hq] at hh
  exact hh
end SharpSparseBases.Algorithm.Binary.GridJobIteration
