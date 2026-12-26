module
public import SharpSparseBases.AlgorithmMachinePivotRoundLoop
public import SharpSparseBases.AlgorithmMachinePivotFullWidth
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotRoundLoop
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
structure Envelope (C s W cap N w:ℕ):Prop where
  hs:0<s
  h1:1<2^w
  hquota:s<2^w
  hweight:W<2^w
  hcap:cap<2^w
  hN:N<2^w
  hpow:s^N<2^w
  hfull:C*s^N<2^w
  hcost:s*(s*cap+N*W)<2^w
  hcross:s*(s*cap+N*W)*(C*s^N)<2^w
theorem source_envelope (d S P C s W cap N:ℕ) (hs:0<s) (hsP:s≤P) (hC:C≤P) (hN:N≤P)
    (hW:W≤2^AxisSelectedWeight.sourceWidth d S)
    (hcap:cap≤(2*P+d+1)*2^AxisSelectedWeight.sourceWidth d S):
    Envelope C s W cap N (AxisCompactWidth.pivotWidth d S P):=by
  let u:=AxisSelectedWeight.sourceWidth d S
  let w:=AxisCompactWidth.pivotWidth d S P
  have hw:w=u+P*P+5*P+d+20:=rfl
  have hp:P≤2^P:=AxisCompactWidth.nat_le_pow P
  have hs' : s≤2^P:=hsP.trans hp
  have hcap':cap≤2^(u+2*P+d+1):=by
    calc cap≤(2*P+d+1)*2^u:=hcap
         _≤2^(2*P+d+1)*2^u:=Nat.mul_le_mul_right _ (AxisCompactWidth.nat_le_pow _)
         _=_:=by rw [←pow_add];congr 1;omega
  have hpow:s^N≤2^(P*P):=by
    calc s^N≤(2^P)^N:=Nat.pow_le_pow_left hs' N
         _≤(2^P)^P:=Nat.pow_le_pow_right (by positivity) hN
         _=_:=by rw [pow_mul]
  have hfull:C*s^N≤2^(P*P+P):=by
    calc C*s^N≤2^P*2^(P*P):=Nat.mul_le_mul (hC.trans hp) hpow
         _=_:=by rw [←pow_add];congr 1;omega
  have hcost:s*cap+N*W≤2^(u+3*P+d+2):=by
    have h₁:s*cap≤2^P*2^(u+2*P+d+1):=Nat.mul_le_mul hs' hcap'
    have h₂:N*W≤2^P*2^u:=Nat.mul_le_mul (hN.trans hp) hW
    rw [←pow_add,show P+(u+2*P+d+1)=u+3*P+d+1 by omega] at h₁
    rw [←pow_add] at h₂
    have h₃:=h₂.trans (Nat.pow_le_pow_right (by decide : 0<2) (show P+u≤u+3*P+d+1 by omega))
    rw [show u+3*P+d+2=(u+3*P+d+1)+1 by omega,pow_succ]
    omega
  have hscaled:s*(s*cap+N*W)≤2^(u+4*P+d+2):=by
    calc _≤2^P*2^(u+3*P+d+2):=Nat.mul_le_mul hs' hcost
         _=_:=by rw [←pow_add];congr 1;omega
  have hcross:s*(s*cap+N*W)*(C*s^N)≤2^(u+P*P+5*P+d+2):=by
    calc _≤2^(u+4*P+d+2)*2^(P*P+P):=Nat.mul_le_mul hscaled hfull
         _=_:=by rw [←pow_add];congr 1;omega
  refine ⟨hs,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change 1<2^w;exact Nat.one_lt_pow (by omega) (by decide)
  all_goals apply lt_of_le_of_lt
  · exact hs'
  · exact Nat.pow_lt_pow_right (by decide) (by omega)
  · exact hW
  · exact Nat.pow_lt_pow_right (by decide) (by omega)
  · exact hcap'
  · exact Nat.pow_lt_pow_right (by decide) (by omega)
  · exact hN.trans hp
  · exact Nat.pow_lt_pow_right (by decide) (by omega)
  · exact hpow
  · exact Nat.pow_lt_pow_right (by decide) (by omega)
  · exact hfull
  · exact Nat.pow_lt_pow_right (by decide) (by omega)
  · exact hscaled
  · exact Nat.pow_lt_pow_right (by decide) (by omega)
  · exact hcross
  · exact Nat.pow_lt_pow_right (by decide) (by omega)
theorem round_safe {C:ℕ} (M:Finset (Fin C)) (ms:List (Finset (Fin C))) (U:Finset (Fin C))
    (w s B W cap N:ℕ) (choices:List Bool) (h:Envelope C s W cap N w)
    (hn:(M::ms).length≤N) (hB:B+(M::ms).length*W≤cap):
    let b:=PivotInteger.choose s B W U M ms
    ∃t≤roundPrice M ms w s choices,Ticks (TM2.step machine) t
      (cfg (some .next) none (ready (M::ms) U w s B W choices))
      (cfg (some .next) none (ready ms (if b then U∪M else U) w s (if b then B+W else B) W (b::choices))):=by
  have hbase:B≤cap:=by omega
  have hplus:B+W≤cap:=by
    simp only [List.length_cons,Nat.add_mul,one_mul] at hB
    omega
  have hm:ms.length≤N:=by simpa only [List.length_cons] using Nat.le_trans (Nat.le_succ ms.length) hn
  have hpow:s^(M::ms).length≤s^N:=Nat.pow_le_pow_right h.hs hn
  have hpow':s^ms.length≤s^N:=Nat.pow_le_pow_right h.hs hm
  have hc0:PivotInteger.costNum s B W (M::ms).length≤s*cap+N*W:=Nat.add_le_add
    (Nat.mul_le_mul_left _ hbase) (Nat.mul_le_mul_right _ hn)
  have hc1:PivotInteger.costNum s (B+W) W ms.length≤s*cap+N*W:=Nat.add_le_add
    (Nat.mul_le_mul_left _ hplus) (Nat.mul_le_mul_right _ hm)
  have hv0:PivotInteger.coverageNum s U (M::ms)≤C*s^N:=
    (PivotInteger.coverageNum_le _ _ _).trans (Nat.mul_le_mul_left _ hpow)
  have hv1:PivotInteger.coverageNum s (U∪M) ms≤C*s^N:=
    (PivotInteger.coverageNum_le _ _ _).trans (Nat.mul_le_mul_left _ hpow')
  have hK:s*cap+N*W≤s*(s*cap+N*W):=by simpa using Nat.mul_le_mul_right (s*cap+N*W) (show 1≤s from h.hs)
  exact encoded_round M ms U w s B W choices h.hs h.h1 h.hquota (lt_of_le_of_lt hbase h.hcap) h.hweight
    (lt_of_le_of_lt hn h.hN) (lt_of_le_of_lt hpow h.hpow) (lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow) h.hfull)
    (lt_of_le_of_lt (hc1.trans hK) h.hcost) (lt_of_le_of_lt hv1 h.hfull)
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ hc0) h.hcost) (lt_of_le_of_lt hv0 h.hfull)
    (lt_of_le_of_lt (Nat.mul_le_mul (hc1.trans hK) hv0) h.hcross)
    (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hc0) hv1) h.hcross)
theorem queue_length {C:ℕ} (ms:List (Finset (Fin C))):
    (TrialList.queueWire (ms.map Bitmap.mask)).length=ms.length*(2*C+2)+1:=by
  rw [TrialList.queueWire_length _ C]
  · simp
  · intro b hb;obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hb;exact Bitmap.mask_length _
theorem pivot_bitfield_length (xs:List Bool):(CoeffLoad.bitField xs).length=2*xs.length+1:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [CoeffLoad.bitField,ih,Nat.mul_add]
theorem records_length (w s:ℕ) (fs:List Bool):
    (PivotFactorWire.records (PivotMissEval.rawWords w s) fs).length=fs.length*(2*w+2):=by
  induction fs with
  | nil=>simp [PivotFactorWire.records]
  | cons f fs ih=>
    simp only [PivotFactorWire.records,List.flatMap_cons,List.length_append,List.length_cons] at ih ⊢
    rw [ih]
    have h:(MultiplierWordEmit.record (PivotMissEval.rawWords w s f)).length=2*w+2:=by
      simp [MultiplierWordEmit.record,PivotMissEval.rawWords,pivot_bitfield_length,bits_length]
    rw [h,Nat.add_mul,one_mul];omega
def countBound (C n w:ℕ):ℕ:=3*(n*(2*C+2)+1)+4+n*(5*C+7)+2+n*(2*w+3)+3
def covBound (C n w:ℕ):ℕ:=
  let q:=n*(2*C+2)+1
  3*q+4+n*(5*C+7)+2+
    (n*(2*w+4)+1+n*(2*w+2)+3+n*(20*w^2+21*w+9)+w+4)+1+
    (C*PivotCoverageLoop.stagePrice C n q w+2)+1
theorem count_bound {C:ℕ} (ms:List (Finset (Fin C))) (w N:ℕ) (h:ms.length≤N):
    PivotDecisionLayout.countPrice ms w≤countBound C N w:=by
  unfold PivotDecisionLayout.countPrice countBound
  rw [queue_length]
  gcongr
theorem cov_bound {C:ℕ} (ms:List (Finset (Fin C))) (w s N:ℕ) (h:ms.length≤N):
    PivotDecisionLayout.coveragePrice ms w s≤covBound C N w:=by
  dsimp [PivotDecisionLayout.coveragePrice,covBound]
  rw [queue_length,records_length,List.length_replicate]
  unfold PivotCoverageLoop.stagePrice
  gcongr
theorem route_price_bound {S D:ℕ} (route:Fin D→Fin S) (src:Fin S→List Bool) (U:ℕ)
    (h:∀i,(src i).length≤U) (i:Fin D):
    LocalRouteCopy.priceFrom route i src≤(D-i.val)*(2*U+4)+1:=by
  rw [LocalRouteCopy.priceFrom]
  split
  · rename_i hi
    have hh:=route_price_bound route src U h ⟨i.val+1,hi⟩
    change LocalRouteCopy.priceFrom route ⟨i.val+1,hi⟩ src≤(D-(i.val+1))*(2*U+4)+1 at hh
    have hm:D-i.val=(D-(i.val+1))+1:=by omega
    rw [hm,Nat.add_mul,one_mul]
    have hsrc:=h (route i)
    omega
  · have hm:D-i.val=1:=by have:=i.isLt;omega
    rw [hm,one_mul]
    have hsrc:=h (route i)
    omega
termination_by D-i.val
decreasing_by omega
set_option linter.unusedTactic false in
theorem setup_bound (w C:ℕ):PivotDecisionSetup.price w C≤12*(2*(w+C)+4)+1:=by
  apply route_price_bound
  intro i;fin_cases i <;> simp [PivotDecisionSetup.templates,bits_length]
def preBound (C N w:ℕ):ℕ:=
  1+(12*(2*(w+C)+4)+2)+
    (countBound C N w+1+(80*w^2+118*w+76)+1+covBound C N w+(9*C+12)+covBound C N w+(40*w^2+54*w+38)+1)+
    (2*C+11*w+16)
def roundBound (C N w H:ℕ):ℕ:=
  let p:=preBound C N w
  p+Fintype.card Bank*(N*(2*C+2)+1+w+C+H+4*p+1)+1+2*C+2*w+8
theorem pre_bound {C:ℕ} (M:Finset (Fin C)) (ms:List (Finset (Fin C))) (w s N:ℕ)
    (h:(M::ms).length≤N):
    prePrice M ms w s≤preBound C N w:=by
  unfold prePrice preBound PivotDecisionLayout.decisionPrice
  have h0:=count_bound (M::ms) w N h
  have h1:=cov_bound (M::ms) w s N h
  have h2:=cov_bound ms w s N (Nat.le_trans (Nat.le_succ _) h)
  have h3:=setup_bound w C
  omega
theorem round_bound {C:ℕ} (M:Finset (Fin C)) (ms:List (Finset (Fin C))) (w s N H:ℕ) (choices:List Bool)
    (h:(M::ms).length≤N) (hH:choices.length≤H):
    roundPrice M ms w s choices≤roundBound C N w H:=by
  dsimp [roundPrice,roundBound,initBound]
  rw [queue_length]
  have hp:=pre_bound M ms w s N h
  gcongr
theorem encoded_all {C:ℕ} (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s B W cap N H:ℕ) (choices:List Bool)
    (h:Envelope C s W cap N w) (hn:ms.length≤N) (hB:B+ms.length*W≤cap)
    (hH:choices.length+ms.length≤H):
    ∃ t≤ms.length*roundBound C N w H+2,∃ (V:Finset (Fin C)) (B':ℕ),
      Ticks (TM2.step machine) t (cfg (some .next) none (ready ms U w s B W choices))
        (cfg none none (ready [] V w s B' W ((PivotInteger.select s W B U ms).reverse++choices))) :=by
  induction ms generalizing U B choices with
  | nil=>
    have h0:TM2.step machine (cfg (some .next) none (ready [] U w s B W choices))=
      some (cfg (some .done) (some false) (ready [] U w s B W choices)):=rfl
    have h1:TM2.step machine (cfg (some .done) (some false) (ready [] U w s B W choices))=
      some (cfg none none (ready [] U w s B W choices)):=rfl
    exact ⟨2,by simp,U,B,by simpa [PivotInteger.select] using ticks_join (ticks_one h0) (ticks_one h1)⟩
  | cons M ms ih=>
    let b:=PivotInteger.choose s B W U M ms
    let U':=if b then U∪M else U
    let B':=if b then B+W else B
    obtain ⟨t,ht,hr⟩:=round_safe M ms U w s B W cap N choices h hn hB
    have hN':ms.length≤N:=Nat.le_trans (Nat.le_succ _) hn
    have hB':B'+ms.length*W≤cap:=by
      simp only [List.length_cons,Nat.add_mul,one_mul] at hB
      unfold B';split <;> omega
    have hH':(b::choices).length+ms.length≤H:=by simp only [List.length_cons] at hH ⊢;omega
    obtain ⟨r,hr',V,B'',rr⟩:=ih U' B' (b::choices) hN' hB' hH'
    have ht':t≤roundBound C N w H:=ht.trans (round_bound M ms w s N H choices hn (by omega))
    have he:(PivotInteger.select s W B U (M::ms)).reverse++choices=
      (PivotInteger.select s W B' U' ms).reverse++b::choices:=by
      change (if b then true::PivotInteger.select s W (B+W) (U∪M) ms else false::PivotInteger.select s W B U ms).reverse++choices=_
      cases hb:b <;> simp [hb,B',U',List.reverse_cons,List.append_assoc]
    rw [he]
    refine ⟨t+r,?_,V,B'',ticks_join hr rr⟩
    simp only [List.length_cons,Nat.add_mul,one_mul]
    omega
theorem encoded_source {C:ℕ} (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (d S P s B W D:ℕ)
    (hs:0<s) (hD:0<D) (hsP:s≤P) (hC:C≤P) (hm:ms.length≤P)
    (hW:W≤2^AxisSelectedWeight.sourceWidth d S)
    (hB:B+ms.length*W≤(2*P+d+1)*2^AxisSelectedWeight.sourceWidth d S):
    let w:=AxisCompactWidth.pivotWidth d S P
    ∃ t≤P*roundBound C P w P+2,∃ (V:Finset (Fin C)) (B':ℕ),
      Ticks (TM2.step machine) t (cfg (some .next) none (ready ms U w s B W []))
        (cfg none none (ready [] V w s B' W ((SharpSparseBases.Algorithm.pivotSelect (1/(s:ℚ)) ((B:ℚ)/D) U
          (PivotInteger.columns D W ms)).reverse))) :=by
  intro w
  obtain ⟨t,ht,V,B',hr⟩:=encoded_all ms U w s B W ((2*P+d+1)*2^AxisSelectedWeight.sourceWidth d S) P P []
    (source_envelope d S P C s W _ P hs hsP hC (le_refl _) hW (le_refl _)) hm hB (by simpa using hm)
  rw [PivotInteger.select_exact s D B W hs hD] at hr
  simp only [List.append_nil] at hr
  exact ⟨t,ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _),V,B',hr⟩
end SharpSparseBases.Algorithm.Binary.PivotRoundLoop
