module
public import SharpSparseBases.AlgorithmMachineGridScoreFit
public import SharpSparseBases.AlgorithmRatNormalizeWidth
public import SharpSparseBases.AlgorithmSampleTrials
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobs
open scoped BigOperators

def rawGridBound (d S:ℕ):ℕ:=(S+1)^(2*(d+2)+d+1)
def gridJobMajorant (d a U:ℕ):ℕ:=(d+2)*U^(3*a+5)
def gridLocalWidth (d a U:ℕ):ℕ:=(2*(a+1)*d+1)*U^(a+2)
def gridRawWord (d a S:ℕ):ℕ:=
  scoreWidth (gridJobMajorant d a (rawGridBound d S)) (gridLocalWidth d a (rawGridBound d S))+2

theorem rawGridBound_pos (d S:ℕ):0<rawGridBound d S:=by unfold rawGridBound;positivity

theorem bounded_raw_sizes (d S m G:ℕ) (hm:m≤S) (hg:G≤m^(2*(d+2))):
    m≤rawGridBound d S ∧ G≤rawGridBound d S :=by
  have hU:0<S+1:=by omega
  constructor
  · calc
      m ≤ S+1:=by omega
      _ = (S+1)^1:=by simp
      _ ≤ rawGridBound d S:=Nat.pow_le_pow_right hU (by omega)
  · calc
      G ≤ m^(2*(d+2)):=hg
      _ ≤ (S+1)^(2*(d+2)):=Nat.pow_le_pow_left (by omega) _
      _ ≤ rawGridBound d S:=Nat.pow_le_pow_right hU (by omega)

theorem bound_job_card (R N T d a U:ℕ) (hU:0<U) (hr:R≤U) (hn:N≤U) (ht:T≤U):
    jobBound R N T d a≤gridJobMajorant d a U:=by
  have h₁:R*(T*N)≤U^3:=by
    calc _≤U*(U*U):=Nat.mul_le_mul hr (Nat.mul_le_mul ht hn)
         _=U^3:=by ring
  have h₂:R*(T*N)^2≤U^5:=by
    calc _≤U*(U*U)^2:=Nat.mul_le_mul hr (Nat.pow_le_pow_left (Nat.mul_le_mul ht hn) _)
         _=U^5:=by ring
  have h₃:R*R*d*(T*T*N)^a≤d*U^(3*a+2):=by
    calc
      _ ≤ U*U*d*(U*U*U)^a:=Nat.mul_le_mul (Nat.mul_le_mul_right d (Nat.mul_le_mul hr hr))
        (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul ht ht) hn) _)
      _ = d*U^(3*a+2):=by
        rw [show U*U*U=U^3 by ring,←pow_mul,pow_add];ring
  have hpow₁:=Nat.pow_le_pow_right hU (show 3≤3*a+5 by omega)
  have hpow₂:=Nat.pow_le_pow_right hU (show 5≤3*a+5 by omega)
  have hpow₃:=Nat.mul_le_mul_left d (Nat.pow_le_pow_right hU (show 3*a+2≤3*a+5 by omega))
  unfold gridJobMajorant jobBound
  rw [Nat.add_mul]
  omega

theorem scoreWidth_mono {J L K M:ℕ} (hJ:J≤K) (hL:L≤M):
    scoreWidth J L≤scoreWidth K M:=by
  unfold scoreWidth
  have h:=Nat.mul_le_mul (show J+1≤K+1 by omega) hL
  omega

theorem gridRawWord_monomial (d a S:ℕ):
    gridRawWord d a S≤
      ((d+3)*(2*(a+1)*d+1)+d+6)*(S+1)^((2*(d+2)+d+1)*(4*a+7)) :=by
  let U:=rawGridBound d S
  have hp:0<U:=rawGridBound_pos d S
  have hu:1≤U^(3*a+5):=Nat.one_le_pow _ _ hp
  have hJ:gridJobMajorant d a U+1≤(d+3)*U^(3*a+5):=by
    unfold gridJobMajorant
    have H: (d+3)*U^(3*a+5)=(d+2)*U^(3*a+5)+U^(3*a+5):=by ring
    rw [H];omega
  have hterm:(gridJobMajorant d a U+1)*gridLocalWidth d a U≤
      (d+3)*(2*(a+1)*d+1)*U^(4*a+7):=by
    calc
      _ ≤ ((d+3)*U^(3*a+5))*gridLocalWidth d a U:=Nat.mul_le_mul_right _ hJ
      _ = _:=by unfold gridLocalWidth;rw [show 4*a+7=(3*a+5)+(a+2) by omega,pow_add];ring
  have htail:gridJobMajorant d a U+4≤(d+6)*U^(4*a+7):=by
    unfold gridJobMajorant
    have H:=Nat.mul_le_mul_left (d+2) (Nat.pow_le_pow_right hp (show 3*a+5≤4*a+7 by omega))
    have h4:4≤4*U^(4*a+7):=by simpa using Nat.mul_le_mul_left 4 (Nat.one_le_pow _ _ hp : 1≤U^(4*a+7))
    rw [show (d+6)*U^(4*a+7)=(d+2)*U^(4*a+7)+4*U^(4*a+7) by ring]
    omega
  change scoreWidth (gridJobMajorant d a U) (gridLocalWidth d a U)+2≤_
  calc
    _ = (gridJobMajorant d a U+1)*gridLocalWidth d a U+(gridJobMajorant d a U+4):=by unfold scoreWidth;omega
    _ ≤ (d+3)*(2*(a+1)*d+1)*U^(4*a+7)+(d+6)*U^(4*a+7):=Nat.add_le_add hterm htail
    _ = _ :=by
      rw [pow_mul]
      change _=((d+3)*(2*(a+1)*d+1)+d+6)*U^(4*a+7)
      ring

theorem sourceT_bound {d S m r:ℕ} (b:Fin d→ℕ) (hm:m≤S) (hr:r≤m) (hb:∀i,b i≤r):
    ∏ i,b i≤rawGridBound d S ∧ r*(∏ i,b i)≤rawGridBound d S:=by
  have hP:∏ i,b i≤(S+1)^d:=by
    calc
      _≤∏ _i:Fin d,(S+1):=Finset.prod_le_prod fun i _=>by have h:=hb i;omega
      _=_:=by simp
  constructor
  · exact hP.trans (Nat.pow_le_pow_right (by omega) (by omega))
  · calc
      _ ≤ (S+1)*(S+1)^d:=Nat.mul_le_mul (by omega) hP
      _ = (S+1)^(d+1):=by rw [pow_succ']
      _ ≤ _:=Nat.pow_le_pow_right (by omega) (by omega)

theorem coefficient_ratio_bound (B RT c:ℕ) (hcB:B≤2^c) (hcRT:RT≤2^c):
    ((-(RT:ℚ)/(B:ℚ)).num.natAbs≤2^c) ∧ ((-(RT:ℚ)/(B:ℚ)).den≤2^c):=by
  by_cases hB:B=0
  · subst B;simp [Nat.one_le_pow _ _ (by decide : 0<(2:ℕ))]
  · apply RationalFits_normalized
    refine ⟨⟨-(RT:ℤ),B,Nat.pos_of_ne_zero hB⟩,?_,?_⟩
    · simp [Fraction.value]
    · constructor
      · simpa using hcRT
      · exact hcB

universe u
variable {d:ℕ} {b:Fin d→ℕ} {Z:Fin d→Type u} {X Y:Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)]

omit [Fintype X] [Fintype Y] [DecidableEq Y] [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)] in
theorem source_coefficient_bounds (B RT c a:ℕ) (hB:B≤2^c) (hRT:RT≤2^c)
    (q:Job X Y b a):
    (coefficient B RT q).num.natAbs≤2^c ∧ (coefficient B RT q).den≤2^c :=by
  have hp:1≤2^c:=Nat.one_le_pow _ _ (by decide)
  cases q with
  | inl q=>simpa [coefficient] using hp
  | inr q=>
    cases q with
    | inl q=>simpa [coefficient] using hp
    | inr q=>
      change ((if q.1=q.2.1 then 0 else -((RT:ℚ)/(B:ℚ))).num.natAbs≤2^c) ∧ ((if q.1=q.2.1 then 0 else -((RT:ℚ)/(B:ℚ))).den≤2^c)
      by_cases he:q.1=q.2.1
      · simpa [he] using hp
      · simpa [he,neg_div] using coefficient_ratio_bound B RT c hB hRT


omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem all_den_num_words_fit (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT:ℚ) (a L:ℕ)
    (hn:∀q:Job X Y b a,num F S base q*(coefficient B RT q).num.natAbs≤2^L)
    (hd:∀q:Job X Y b a,effectiveDen S B RT q≤2^L):
    let w:=scoreWidth (Fintype.card (Job X Y b a)) L
    (∀q:Job X Y b a,num F S base q<2^w ∧ den S q<2^w ∧
      effectiveDen S B RT q<2^w ∧ num F S base q*(coefficient B RT q).num.natAbs<2^w) ∧
    commonDen (X:=X) (Y:=Y) S B RT a<2^w:=by
  dsimp only
  let J:=Fintype.card (Job X Y b a)
  let w:=scoreWidth J L
  have hL:L<w:=by unfold w scoreWidth;have h:=Nat.le_mul_of_pos_left L (by omega:0<J+1);omega
  have hpow:2^L<2^w:=Nat.pow_lt_pow_right (by decide) hL
  constructor
  · intro q
    have hD:den S q≤effectiveDen S B RT q:=Nat.le_mul_of_pos_right _ (coefficient B RT q).den_pos
    have hD':den S q<2^w:=(hD.trans (hd q)).trans_lt hpow
    exact ⟨(num_le_den F S base q).trans_lt hD',hD',(hd q).trans_lt hpow,(hn q).trans_lt hpow⟩
  · have hprod:commonDen (X:=X) (Y:=Y) S B RT a≤2^(L*J):=by
      unfold commonDen
      calc
        _ ≤ ∏ _q:Job X Y b a,2^L:=Finset.prod_le_prod fun q _=>hd q
        _ = _:=by simp [J,pow_mul]
    exact hprod.trans_lt (Nat.pow_lt_pow_right (by decide) (by change L*J<(J+1)*L+J+2;rw [Nat.add_mul,Nat.mul_comm L J];omega))
/- Actual raw small-guard source parameter widths. The two extra bits are
    reserved for the sum of one positive part and the other negative part. -/
omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem source_grid_width (F:Finset (GridCell X Y Z)) (S T:GridSupports Z b)
    (baseS:SupportAssignment S) (baseT:SupportAssignment T)
    (a m r G rawSize:ℕ) (hm:m≤rawSize) (hg:G≤m^(2*(d+2))) (hr:r≤m)
    (hb:∀i,b i≤r) (hR:Fintype.card X≤G) (hN:Fintype.card Y≤G)
    (hS:∀s,(S s).card≤G) (hT:∀s,(T s).card≤G):
    let U:=rawGridBound d rawSize
    let B:=((r*(∏ i,b i))/(2*ceilRoot (4*(d+2)) G))^a
    let RT:=Fintype.card X*(r*(∏ i,b i))
    let w:=scoreWidth (Fintype.card (Job X Y b a)) (gridLocalWidth d a U)
    w+2≤gridRawWord d a rawSize ∧
    GridScoreLoop.valid w 0 0 (termList F S baseS B RT a) ∧
    GridScoreLoop.valid w 0 0 (termList F T baseT B RT a) ∧
    (∀q:Job X Y b a,den S q≤U^(2*(a+1)*d) ∧ num F S baseS q≤U^(2*(a+1)*d)) ∧
    positivePart F S baseS B RT a+negativePart F T baseT B RT a<2^(w+1) ∧
    positivePart F T baseT B RT a+negativePart F S baseS B RT a<2^(w+1) ∧
    ((∀q:Job X Y b a,num F S baseS q<2^w ∧ den S q<2^w ∧ effectiveDen S B RT q<2^w ∧ num F S baseS q*(coefficient B RT q).num.natAbs<2^w) ∧ commonDen (X:=X) (Y:=Y) S B RT a<2^w) ∧
    ((∀q:Job X Y b a,num F T baseT q<2^w ∧ den T q<2^w ∧ effectiveDen T B RT q<2^w ∧ num F T baseT q*(coefficient B RT q).num.natAbs<2^w) ∧ commonDen (X:=X) (Y:=Y) T B RT a<2^w) :=by
  dsimp only
  let U:=rawGridBound d rawSize
  let B:=((r*(∏ i,b i))/(2*ceilRoot (4*(d+2)) G))^a
  let RT:=Fintype.card X*(r*(∏ i,b i))
  let p:=U^(a+2)
  let L:=gridLocalWidth d a U
  let J:=Fintype.card (Job X Y b a)
  let w:=scoreWidth J L
  have hpU:0<U:=rawGridBound_pos d rawSize
  obtain ⟨hmU,hgU⟩:=bounded_raw_sizes d rawSize m G hm hg
  obtain ⟨hprod,hTprod⟩:=sourceT_bound b hm hr hb
  have hRU:=hR.trans hgU
  have hNU:=hN.trans hgU
  have hJ:J≤gridJobMajorant d a U:=by
    unfold J
    rw [job_card]
    apply bound_job_card _ _ _ _ _ _ hpU hRU hNU
    simpa [GridIndex,Fintype.card_pi] using hprod
  have hL:L=p*(2*(a+1)*d)+p:=by unfold L gridLocalWidth p;ring
  have hB:B≤p:=by
    calc
      B ≤ (r*(∏ i,b i))^a:=Nat.pow_le_pow_left (Nat.div_le_self _ _) _
      _ ≤ U^a:=Nat.pow_le_pow_left hTprod _
      _ ≤ p:=Nat.pow_le_pow_right hpU (by omega)
  have hRT:RT≤p:=by
    calc
      RT ≤ U*U:=Nat.mul_le_mul hRU hTprod
      _ = U^2:=by ring
      _ ≤ p:=Nat.pow_le_pow_right hpU (by omega)
  have hUp:U≤p:=by
    calc U=U^1:=by simp
         _≤p:=Nat.pow_le_pow_right hpU (by omega)
  have hp2:p≤2^p:=Nat.le_of_lt Nat.lt_two_pow_self
  have hcoef:=source_coefficient_bounds (X:=X) (Y:=Y) (b:=b) B RT p a (hB.trans hp2) (hRT.trans hp2)
  have hS2 (s:GridSlot b):(S s).card≤2^p:=((hS s).trans hgU).trans (hUp.trans hp2)
  have hT2 (s:GridSlot b):(T s).card≤2^p:=((hT s).trans hgU).trans (hUp.trans hp2)
  have hvS:=source_width_valid F S baseS B RT a p p hS2 (fun q=>(hcoef q).1) (fun q=>(hcoef q).2)
  have hvT:=source_width_valid F T baseT B RT a p p hT2 (fun q=>(hcoef q).1) (fun q=>(hcoef q).2)
  have hnS (q:Job X Y b a):num F S baseS q*(coefficient B RT q).num.natAbs≤2^L:=by
    rw [hL];exact (term_bound_from_support F S baseS B RT q p p hS2 (hcoef q).1 (hcoef q).2).1
  have hdS (q:Job X Y b a):effectiveDen S B RT q≤2^L:=by
    rw [hL];exact (term_bound_from_support F S baseS B RT q p p hS2 (hcoef q).1 (hcoef q).2).2
  have hnT (q:Job X Y b a):num F T baseT q*(coefficient B RT q).num.natAbs≤2^L:=by
    rw [hL];exact (term_bound_from_support F T baseT B RT q p p hT2 (hcoef q).1 (hcoef q).2).1
  have hdT (q:Job X Y b a):effectiveDen T B RT q≤2^L:=by
    rw [hL];exact (term_bound_from_support F T baseT B RT q p p hT2 (hcoef q).1 (hcoef q).2).2
  obtain ⟨hpS,hmS⟩:=score_parts_fit F S baseS B RT a L hnS hdS
  obtain ⟨hpT,hmT⟩:=score_parts_fit F T baseT B RT a L hnT hdT
  refine ⟨Nat.add_le_add_right (scoreWidth_mono hJ le_rfl) _,?_,?_,?_,?_,?_,?_,?_⟩
  · change GridScoreLoop.valid w 0 0 (termList F S baseS B RT a)
    unfold w
    rw [hL]
    exact hvS
  · change GridScoreLoop.valid w 0 0 (termList F T baseT B RT a)
    unfold w
    rw [hL]
    exact hvT
  · intro q
    have hD:=den_bound S q U hpU (fun s=>(hS s).trans hgU)
    exact ⟨hD,(num_le_den F S baseS q).trans hD⟩
  · change positivePart F S baseS B RT a+negativePart F T baseT B RT a<2^(w+1)
    change positivePart F S baseS B RT a<2^w at hpS
    change negativePart F T baseT B RT a<2^w at hmT
    rw [pow_succ];omega
  · change positivePart F T baseT B RT a+negativePart F S baseS B RT a<2^(w+1)
    change positivePart F T baseT B RT a<2^w at hpT
    change negativePart F S baseS B RT a<2^w at hmS
    rw [pow_succ];omega
  · exact all_den_num_words_fit F S baseS B RT a L hnS hdS
  · exact all_den_num_words_fit F T baseT B RT a L hnT hdT

end SharpSparseBases.Algorithm.Binary.GridJobs
