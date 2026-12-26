module
public import SharpSparseBases.AlgorithmMachineTwoTableJobBound
public import SharpSparseBases.AlgorithmMachineTwoTableLoop
public import SharpSparseBases.AlgorithmMachineRunGrowth
import Mathlib.Tactic

/-! Uniform charged repetition clock from a bound on the genuine
source job trace. Scratch growth is linear per job, never multiplied
by the cost of rearming the same retained words. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoLoopClock
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoTableLoop LocalOdometer

theorem copy_price {S D:ℕ} (route:Fin D→Fin S) (i:Fin D) (src:Fin S→List Bool)
    (W:ℕ) (h:∀ j,(src j).length≤W):
    LocalRouteCopy.priceFrom route i src≤(D-i.val)*(2*W+4)+1:=by
  rw [LocalRouteCopy.priceFrom]
  have hi:=h (route i)
  split
  · rename_i hn
    have hr:=copy_price route ⟨i.val+1,hn⟩ src W h
    change LocalRouteCopy.priceFrom route ⟨i.val+1,hn⟩ src≤(D-(i.val+1))*(2*W+4)+1 at hr
    have he:D-i.val=(D-(i.val+1))+1:=by omega
    rw [he,Nat.add_mul];omega
  · have he:D-i.val=1:=by omega
    rw [he,Nat.one_mul];omega
termination_by D-i.val
decreasing_by omega

theorem drain_price {D:ℕ} (i:Fin D) (dst:Fin D→List Bool)
    (W:ℕ) (h:∀ j,(dst j).length≤W):
    LocalRouteDrain.priceFrom i dst≤(D-i.val)*(W+1)+1:=by
  rw [LocalRouteDrain.priceFrom]
  have hi:=h i
  split
  · rename_i hn
    have hr:=drain_price ⟨i.val+1,hn⟩ dst W h
    change LocalRouteDrain.priceFrom ⟨i.val+1,hn⟩ dst≤(D-(i.val+1))*(W+1)+1 at hr
    have he:D-i.val=(D-(i.val+1))+1:=by omega
    rw [he,Nat.add_mul];omega
  · have he:D-i.val=1:=by omega
    rw [he,Nat.one_mul];omega
termination_by D-i.val
decreasing_by omega

theorem source_words_bound (template:Scratch→List Bool) (rank:Fin 3→List Bool) (W:ℕ)
    (ht:∀ j,(template j).length≤W) (hr:∀ i,(rank i).length≤W):
    ∀ j,(TwoFrameRearm.sourceWords template rank j).length≤W:=by
  intro j;cases j with
  | inl j=>exact ht j
  | inr j=>exact hr j

theorem refill_bound (pair:Bool) (j:JobBank→List Bool) (template:Scratch→List Bool) (rank:Fin 3→List Bool)
    (W:ℕ) (hj:Bounded j W) (ht:∀ k,(template k).length≤W) (hr:∀ k,(rank k).length≤W):
    Bounded (TwoFrameRearm.refill pair j template rank) W:=by
  intro k;unfold TwoFrameRearm.refill
  split
  · exact source_words_bound template rank W ht hr _
  · exact hj k

def oneBound (D W U T:ℕ):ℕ:=D*(W+1)+1+D*(2*W+4)+1+1+T+(3*(U+2)+1)+1

theorem one_bounded (pair a:Bool) (rad:Fin 3→ℕ) (hr:∀i,0<rad i) (U n W T:ℕ) (hU:∀i,rad i≤U)
    (j j':JobBank→List Bool) (template:Scratch→List Bool) (t:ℕ) (ht:t≤T)
    (hJ:Bounded j W) (hTmp:∀ i,(template i).length≤W) (hW:U≤W)
    (h:Ticks (TM2.step (TwoTableJob.machine pair a)) t
      ⟨some (.copy .take),none,TwoFrameRearm.refill pair j template (iterate (initialState rad) n).1⟩
      ⟨none,none,j'⟩):
    ∃ v≤oneBound TwoFrameRearm.D W U T,Ticks (TM2.step (machine pair a)) v
      (cfg start none j template (iterate (initialState rad) n))
      (cfg (if overflow (iterate (initialState rad) n) then .done else start)
        none j' template (iterate (initialState rad) (n+1))) ∧ Bounded j' (W+5*T):=by
  let s:=iterate (initialState rad) n
  let z:=iterate (initialState rad) (n+1)
  have hRank:∀ i,(s.1 i).length≤W:=by
    intro i
    have h:=LocalOdometer.iterate_radix (initialState rad) n i
    rw [LocalOdometer.initial_radix _ hr] at h
    change (s.1 i).length+(s.2 i).length+1=rad i at h
    have hh:=hU i
    omega
  have hd:TwoFrameRearm.drainPrice j≤TwoFrameRearm.D*(W+1)+1:=by
    unfold TwoFrameRearm.drainPrice
    simpa using drain_price ⟨0,TwoFrameRearm.nonempty_scratch⟩ (fun i=>j (TwoFrameRearm.scratchEquiv.symm i).val) W (fun i=>hJ _)
  have hc:TwoFrameRearm.copyPrice pair template s.1≤TwoFrameRearm.D*(2*W+4)+1:=by
    unfold TwoFrameRearm.copyPrice
    simpa using copy_price (TwoFrameRearm.routeFin pair) ⟨0,TwoFrameRearm.nonempty_scratch⟩
      (fun i=>TwoFrameRearm.sourceWords template s.1 (TwoFrameRearm.sourceEquiv.symm i)) W
      (fun i=>source_words_bound template s.1 W hTmp hRank _)
  have h₁:=rearm_stage pair a j template s
  have h₂:=job_stage pair a _ j' template s t h
  obtain ⟨u,hu,h₃⟩:=advance_stage pair a rad hr U n hU j' template
  have h₄:TM2.step (machine pair a) (cfg (.after (overflow s)) (some (overflow s)) j' template z)=
    some (cfg (if overflow s then .done else start) none j' template z):=rfl
  have hGrow:=run_bound (TwoTableJob.machine pair a) h W 5
    (refill_bound pair j template s.1 W hJ hTmp hRank) (TwoTableJob.stack_calls pair a)
  refine ⟨_,?_,ticks_join (ticks_join (ticks_join h₁ h₂) h₃) (ticks_one h₄),?_⟩
  · unfold oneBound;omega
  · intro j;exact (hGrow j).trans (by omega)

/-- Actual all-row loop polynomial, parameterized by a bound on each
actual source job's paid trace, not by any claimed final answer. -/
theorem until_bound (pair a:Bool) (rad:Fin 3→ℕ) (hr:∀i,0<rad i) (U n W T:ℕ) (hU:∀i,rad i≤U)
    (jobs:ℕ→JobBank→List Bool) (template:Scratch→List Bool)
    (H:∀ m,m<capacity (initialState rad)→∃ t≤T,Ticks (TM2.step (TwoTableJob.machine pair a)) t
      ⟨some (.copy .take),none,TwoFrameRearm.refill pair (jobs m) template (iterate (initialState rad) m).1⟩
      ⟨none,none,jobs (m+1)⟩)
    (hn:n<capacity (initialState rad))
    (hW:U≤W) (hJ:Bounded (jobs n) W) (hTmp:∀ j,(template j).length≤W):
    let c:=capacity (initialState rad)-n
    let A:=W+c*5*T
    ∃ v≤c*oneBound TwoFrameRearm.D A U T,Ticks (TM2.step (machine pair a)) v
      (cfg start none (jobs n) template (iterate (initialState rad) n))
      (cfg .done none (jobs (capacity (initialState rad))) template
        (iterate (initialState rad) (capacity (initialState rad)))) ∧
      Bounded (jobs (capacity (initialState rad))) A:=by
  intro c A
  obtain ⟨t,ht,h⟩:=H n hn
  obtain ⟨v,hv,hstep,hGrow⟩:=one_bounded pair a rad hr U n W T hU (jobs n) (jobs (n+1)) template t ht hJ hTmp hW h
  have ho:=LocalOdometer.iterate_overflow rad n hn
  have hmono:oneBound TwoFrameRearm.D W U T≤oneBound TwoFrameRearm.D A U T:=by
    have hWA:W≤A:=by dsimp [A];omega
    unfold oneBound
    have h1:=Nat.mul_le_mul_left TwoFrameRearm.D (show W+1≤A+1 by omega)
    have h2:=Nat.mul_le_mul_left TwoFrameRearm.D (show 2*W+4≤2*A+4 by omega)
    omega
  by_cases he:n+1=capacity (initialState rad)
  · simp [ho,he] at hstep
    have hc:c=1:=by dsimp [c];omega
    have hA:A=W+5*T:=by dsimp [A];rw [hc,Nat.one_mul]
    refine ⟨v,?_,hstep,?_⟩
    · rw [hc,Nat.one_mul];exact hv.trans hmono
    · rw [←he,hA];exact hGrow
  · simp [ho,he] at hstep
    obtain ⟨u,hu,hnext,hend⟩:=until_bound pair a rad hr U (n+1) (W+5*T) T hU jobs template H (by omega)
      (by omega) hGrow (fun j=>(hTmp j).trans (by omega))
    have hc:c=(capacity (initialState rad)-(n+1))+1:=by dsimp [c];omega
    have hA:W+5*T+(capacity (initialState rad)-(n+1))*5*T=A:=by
      dsimp [A];rw [hc,Nat.add_mul,Nat.add_mul,Nat.one_mul];omega
    change u≤(capacity (initialState rad)-(n+1))*oneBound TwoFrameRearm.D
      (W+5*T+(capacity (initialState rad)-(n+1))*5*T) U T at hu
    rw [hA] at hu hend
    refine ⟨v+u,?_,ticks_join hstep hnext,hend⟩
    rw [hc,Nat.add_mul,Nat.one_mul]
    omega
termination_by capacity (initialState rad)-n
decreasing_by omega

theorem encoded_bound (pair a:Bool) (rad:Fin 3→ℕ) (hr:∀i,0<rad i) (U W T:ℕ) (hU:∀i,rad i≤U)
    (jobs:ℕ→JobBank→List Bool) (template:Scratch→List Bool)
    (H:∀ m,m<capacity (initialState rad)→∃ t≤T,Ticks (TM2.step (TwoTableJob.machine pair a)) t
      ⟨some (.copy .take),none,TwoFrameRearm.refill pair (jobs m) template (iterate (initialState rad) m).1⟩
      ⟨none,none,jobs (m+1)⟩)
    (hW:U≤W) (hJ:Bounded (jobs 0) W) (hTmp:∀ j,(template j).length≤W):
    let c:=capacity (initialState rad)
    ∃ v≤c*oneBound TwoFrameRearm.D (W+c*5*T) U T+1,
      Ticks (TM2.step (machine pair a)) v
        (cfg start none (jobs 0) template (initialState rad))
        ⟨none,none,owners (jobs c) template (iterate (initialState rad) c)⟩ ∧
      Bounded (jobs c) (W+c*5*T):=by
  intro c
  have hpos:0<capacity (initialState rad):=(LocalOdometer.initial_rank rad) ▸ LocalOdometer.rank_lt_capacity (initialState rad)
  obtain ⟨v,hv,h,hEnd⟩:=until_bound pair a rad hr U 0 W T hU jobs template H hpos hW hJ hTmp
  simp only [Nat.sub_zero] at hv hEnd
  refine ⟨v+1,by exact Nat.add_le_add_right hv 1,?_,hEnd⟩
  exact ticks_join h (ticks_one rfl)

end SharpSparseBases.Algorithm.Binary.TwoLoopClock
