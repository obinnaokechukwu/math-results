module
public import SharpSparseBases.AlgorithmMachineTwoSourceRow
import Mathlib.Tactic

/-! Uniform polynomial bounds for the actual h=2 raw descriptor
generator in table dimension, selected prefix length and word width. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoSourceClock
open Turing
open ConditionalTM2 (Ticks)
open TwoColumnSource TwoSourceRow

theorem counter_wire_length (cs:List ℕ):
    (HistogramBump.wire cs).length=cs.sum+cs.length :=by
  induction cs with
  | nil=>rfl
  | cons c cs ih=>simp [HistogramBump.wire,HistogramBump.counter,List.length_flatMap] at *;omega

theorem counter_bump (cs:List ℕ) (j:ℕ) (hj:j<cs.length):
    (HistogramBump.wire (HistogramBump.bump cs j)).length=(HistogramBump.wire cs).length+1 :=by
  induction cs generalizing j with
  | nil=>simp at hj
  | cons c cs ih=>
    cases j with
    | zero=>simp [HistogramBump.bump,counter_wire_length];omega
    | succ j=>
      have h:=ih j (by simpa using hj)
      simp [HistogramBump.bump,counter_wire_length] at h ⊢
      have hh:=HistogramBump.bump_length cs j
      omega

theorem take_bound (cs:List ℕ) (j:ℕ):
    (HistogramBump.wire (cs.take j)).length≤(HistogramBump.wire cs).length:=by
  have h:HistogramBump.wire cs=HistogramBump.wire (cs.take j)++HistogramBump.wire (cs.drop j):=by rw [←HistogramBump.wire_append,List.take_append_drop]
  rw [h,List.length_append]
  omega

theorem histogram_clock (pre cs:List ℕ) (h:∀ j∈pre,j<cs.length):
    PrefixHistogram.scanPrice cs pre≤
      pre.length*(2*cs.length+2*(HistogramBump.wire cs).length+2*pre.length+5)+2 :=by
  induction pre generalizing cs with
  | nil=>simp [PrefixHistogram.scanPrice]
  | cons j pre ih=>
    have hj:=h j (by simp)
    have hL:=HistogramBump.bump_length cs j
    have hW:=counter_bump cs j hj
    have hT:=take_bound cs j
    have h' := ih (HistogramBump.bump cs j) (by intro a ha;rw [hL];exact h a (by simp [ha]))
    rw [hL,hW] at h'
    simp only [PrefixHistogram.scanPrice,List.length_cons]
    have hEq:2*cs.length+2*((HistogramBump.wire cs).length+1)+2*pre.length+5=
      2*cs.length+2*(HistogramBump.wire cs).length+2*(pre.length+1)+5:=by omega
    rw [hEq] at h'
    rw [Nat.add_mul]
    omega

theorem source_histogram_clock {N p:ℕ} (pre:Fin p→Fin N):
    PrefixHistogram.scanPrice (List.replicate N 0) (ranks pre)≤p*(4*N+2*p+5)+2 :=by
  have h:=histogram_clock (ranks pre) (List.replicate N 0) (by simpa using ranks_mem pre)
  simpa [ranks_length,counter_wire_length,show 2*N+2*N=4*N by omega] using h

theorem sum_le_bound (l:List ℕ) (B:ℕ) (h:∀ a∈l,a≤B):l.sum≤l.length*B :=by
  induction l with
  | nil=>simp
  | cons a l ih=>
    have ha:=h a (by simp)
    have hl:=ih (by intro b hb;exact h b (by simp [hb]))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem rank_wire_length (row:List ℕ):
    (PrefixRankAppend.wire row).length=(row.map fun j=>j+2).sum+1 :=by
  induction row with
  | nil=>rfl
  | cons a l ih=>
    simp [PrefixRankAppend.wire,Recount.addrWire,List.length_flatMap] at *
    omega

theorem mask_clock {N r:ℕ} (v:Fin r→Fin N) (a:Fin r):
    5*(PrefixRankAppend.wire (ranks v)).length+(((ranks v).map fun j=>4*j+6).sum)+3*(v a).val+16
      ≤ 5*(r*(N+2)+1)+r*(4*N+6)+3*N+16 :=by
  have h₁:=sum_le_bound ((ranks v).map fun j=>j+2) (N+2) (by
    intro n hn;obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hn;have h:=ranks_mem v j hj;omega)
  have h₂:=sum_le_bound ((ranks v).map fun j=>4*j+6) (4*N+6) (by
    intro n hn;obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hn;have h:=ranks_mem v j hj;omega)
  simp only [List.length_map,ranks_length] at h₁ h₂
  rw [rank_wire_length]
  have h:= (v a).isLt
  omega

theorem kind_width (k:TwoPlanList.Kind):k.wire.length≤5:=by cases k <;> simp [TwoPlanList.Kind.wire]
theorem column_step_bound (pair:Bool) (w P:ℕ) (c:TwoColumnRows.Column) (h:c.n≤P):
    TwoColumnRows.columnPrice pair w c≤(2*w+4)*P+5*w+35 :=by
  have hK:=kind_width (c.kind pair)
  have hm:=Nat.mul_le_mul_right (2*w+3) h
  unfold TwoColumnRows.columnPrice
  cases pair <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> nlinarith

theorem col_wire_width (w:ℕ) (k:TwoPlanList.Kind×ℕ):
    (TwoFactorRows.columnWire w k).length≤2*w+13:=by
  have h:=kind_width k.1
  rw [TwoFactorRows.columnWire,CompactBounds.record_length,bits_length]
  omega

theorem wire_sum_bound (pair:Bool) (w:ℕ) (cs:List TwoColumnRows.Column):
    (TwoColumnRows.rawWire pair w cs).length≤cs.length*(2*w+13):=by
  induction cs with
  | nil=>simp [TwoColumnRows.rawWire]
  | cons c cs ih=>
    have h:=col_wire_width w (c.spec pair)
    simp only [TwoColumnRows.rawWire,List.map_cons,List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

theorem columns_clock (pair:Bool) (w P:ℕ) (cs:List TwoColumnRows.Column) (h:∀ c∈cs,c.n≤P):
    TwoColumnRows.totalPrice pair w cs []≤cs.length*((2*w+4)*P+7*w+48)+4 :=by
  have hs:=sum_le_bound (cs.map (TwoColumnRows.columnPrice pair w)) ((2*w+4)*P+5*w+35) (by
    intro n hn;obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hn;exact column_step_bound pair w P c (h c hc))
  simp only [List.length_map] at hs
  have hw:=wire_sum_bound pair w cs
  unfold TwoColumnRows.totalPrice
  simp only [List.length_nil,Nat.add_zero]
  rw [show (2*w+4)*P+7*w+48=((2*w+4)*P+5*w+35)+(2*w+13) by omega,Nat.mul_add]
  omega

end SharpSparseBases.Algorithm.Binary.TwoSourceClock
