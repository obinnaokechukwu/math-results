module
public import SharpSparseBases.AlgorithmMachineGridScoreOnlineCompare
public import SharpSparseBases.AlgorithmMachineGridRawWidthPadding
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridOnline
open GridJobs
open scoped BigOperators
universe u
variable {d a:ℕ} {b:Fin d→ℕ} {Z:Fin d→Type u} {X Y:Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)]

omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem raw_online_parameter_width (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (m r G rawSize:ℕ) (hm:m≤rawSize) (hg:G≤m^(2*(d+2))) (hr:r≤m)
    (hb:∀i,b i≤r) (hR:Fintype.card X≤G) (hN:Fintype.card Y≤G) (hS:∀s,(S s).card≤G):
    let U:=rawGridBound d rawSize
    let B:=((r*(∏ i,b i))/(2*ceilRoot (4*(d+2)) G))^a
    let RT:=Fintype.card X*(r*(∏ i,b i))
    let p:=U^(a+2)
    let J:=Fintype.card (Job X Y b a)
    J≤gridJobMajorant d a U ∧ B≤2^p ∧ RT≤2^p ∧
      (∀s,(S s).card≤2^p) ∧
      (∀q:Job X Y b a,(rawAtom F S base B RT q).num≤2^(gridLocalWidth d a U) ∧
        (rawAtom F S base B RT q).den≤2^(gridLocalWidth d a U)) :=by
  dsimp only
  let U:=rawGridBound d rawSize
  let B:=((r*(∏ i,b i))/(2*ceilRoot (4*(d+2)) G))^a
  let RT:=Fintype.card X*(r*(∏ i,b i))
  let p:=U^(a+2)
  let J:=Fintype.card (Job X Y b a)
  have hpU:0<U:=rawGridBound_pos d rawSize
  obtain ⟨_,hgU⟩:=bounded_raw_sizes d rawSize m G hm hg
  obtain ⟨hprod,hTprod⟩:=sourceT_bound b hm hr hb
  have hRU:=hR.trans hgU
  have hNU:=hN.trans hgU
  have hJ:J≤gridJobMajorant d a U:=by
    unfold J
    rw [job_card]
    apply bound_job_card _ _ _ _ _ _ hpU hRU hNU
    simpa [GridIndex,Fintype.card_pi] using hprod
  have hp2:p≤2^p:=Nat.le_of_lt Nat.lt_two_pow_self
  have hB:B≤2^p:=by
    calc
      B ≤ (r*(∏ i,b i))^a:=Nat.pow_le_pow_left (Nat.div_le_self _ _) _
      _ ≤ U^a:=Nat.pow_le_pow_left hTprod _
      _ ≤ p:=Nat.pow_le_pow_right hpU (by omega)
      _ ≤ _:=hp2
  have hRT:RT≤2^p:=by
    calc
      RT ≤ U*U:=Nat.mul_le_mul hRU hTprod
      _ = U^2:=by ring
      _ ≤ p:=Nat.pow_le_pow_right hpU (by omega)
      _ ≤ _:=hp2
  have hUp:U≤p:=by calc U=U^1:=by simp
                       _≤p:=Nat.pow_le_pow_right hpU (by omega)
  have hS2 (s:GridSlot b):(S s).card≤2^p:=((hS s).trans hgU).trans (hUp.trans hp2)
  refine ⟨hJ,hB,hRT,hS2,?_⟩
  intro q
  have hL:gridLocalWidth d a U=p*(2*(a+1)*d)+p:=by unfold gridLocalWidth p;ring
  rw [hL]
  exact rawAtom_bound F S base B RT p p hB hRT hS2 q

omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem raw_online_next_shared_width (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (m r G rawSize:ℕ) (hm:m≤rawSize) (hg:G≤m^(2*(d+2))) (hr:r≤m)
    (hb:∀i,b i≤r) (hR:Fintype.card X≤G) (hN:Fintype.card Y≤G) (hS:∀s,(S s).card≤G)
    (qs:List (Job X Y b a)) (hqs:qs.length≤Fintype.card (Job X Y b a)) (k:ℕ) (hk:k<qs.length):
    let U:=rawGridBound d rawSize
    let B:=((r*(∏ i,b i))/(2*ceilRoot (4*(d+2)) G))^a
    let RT:=Fintype.card X*(r*(∏ i,b i))
    let J:=Fintype.card (Job X Y b a)
    let L:=gridLocalWidth d a U
    let w:=scoreWidth J L
    let s:=((qs.take k).map (rawAtom F S base B RT)).foldl step zero
    let q:=rawAtom F S base B RT qs[k]
    w+2≤gridRawWord d a rawSize ∧
    s.den<2^w ∧ s.pos<2^w ∧ s.neg<2^w ∧ q.num<2^w ∧ q.den<2^w ∧
      s.den*q.num<2^w ∧ (step s q).den<2^w ∧ (step s q).pos<2^w ∧ (step s q).neg<2^w:=by
  dsimp only
  let U:=rawGridBound d rawSize
  let B:=((r*(∏ i,b i))/(2*ceilRoot (4*(d+2)) G))^a
  let RT:=Fintype.card X*(r*(∏ i,b i))
  let p:=U^(a+2)
  let J:=Fintype.card (Job X Y b a)
  let L:=gridLocalWidth d a U
  let w:=scoreWidth J L
  obtain ⟨hJ,hB,hRT,hS2,_⟩:=raw_online_parameter_width (a:=a) F S base m r G rawSize hm hg hr hb hR hN hS
  refine ⟨Nat.add_le_add_right (scoreWidth_mono hJ le_rfl) _,?_⟩
  have hL:L=p*(2*(a+1)*d)+p:=by unfold L gridLocalWidth p;ring
  have H:=raw_source_next_words F S base B RT p p hB hRT hS2 qs J hqs k hk
  change _ at H
  change
    let s:=((qs.take k).map (rawAtom F S base B RT)).foldl step zero
    let q:=rawAtom F S base B RT qs[k]
    s.den<2^w ∧ s.pos<2^w ∧ s.neg<2^w ∧ q.num<2^w ∧ q.den<2^w ∧
      s.den*q.num<2^w ∧ (step s q).den<2^w ∧ (step s q).pos<2^w ∧ (step s q).neg<2^w
  unfold w
  rw [hL]
  exact H

end SharpSparseBases.Algorithm.Binary.GridOnline
