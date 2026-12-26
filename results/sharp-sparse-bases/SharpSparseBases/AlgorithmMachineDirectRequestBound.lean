module
public import SharpSparseBases.AlgorithmMachineDirectRequestTape
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DirectRequestLoop
open SharpSparseBases.Algorithm PivotAttemptCycle
open Turing Turing.TM2to1 CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
theorem flat_length_bound {A B:Type} (l:List A) (f:A→List B) (k:ℕ) (h:∀x∈l,(f x).length≤k):
 (l.flatMap f).length≤l.length*k:=by
 induction l with
 | nil=>simp
 | cons x xs ih=>
   have h1:=h x (by simp)
   have h2:=ih (fun a ha=>h a (by simp [ha]))
   simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul]
   omega

def rowSize (p:ℕ):ℕ:=p*(p+2)+1
def tableSize (p:ℕ):ℕ:=p*(2*rowSize p+3)+1
def requestSize (p:ℕ):ℕ:=p*(p*(3*p+6)+2)+1
theorem table_bound {R r N:ℕ} (T:TwoTable R r N) (p:ℕ) (hR:R≤p) (hr:r≤p) (hN:N≤p):
 (TwoTableRead.tableWire (TwoTableRead.sourceRows T)).length≤tableSize p:=by
 let rows:=TwoTableRead.sourceRows T
 have hrow:∀s∈rows,s.length≤rowSize p:=by
   intro s hs
   obtain ⟨x,rfl⟩:=List.mem_ofFn.mp hs
   let rs:=TwoColumnSource.ranks (fun a=>T.F x a emptyMiddle)
   have hv:∀y∈rs,(Recount.addrWire y).length≤p+2:=by
     intro y hy
     rw [show rs=List.ofFn (fun a:Fin r=>(T.F x a emptyMiddle).val) by simp [rs,TwoColumnSource.ranks,List.map_ofFn,Function.comp_def]] at hy
     obtain ⟨a,rfl⟩:=List.mem_ofFn.mp hy
     have H: (T.F x a emptyMiddle).val<N:=(T.F x a emptyMiddle).isLt
     simp [Recount.addrWire];omega
   have H:=flat_length_bound rs Recount.addrWire (p+2) hv
   have he:rs.length=r:=by simp [rs,TwoColumnSource.ranks]
   rw [he] at H
   have hh:=Nat.mul_le_mul_right (p+2) hr
   change (PrefixRankAppend.wire rs).length≤rowSize p
   simp only [PrefixRankAppend.wire,rowSize,List.length_append,List.length_singleton]
   omega
 have hb:=flat_length_bound rows TwoTableRead.rowRecord (2*rowSize p+3) (fun s hs=>by rw [TwoTableRead.row_record_length];have H:=hrow s hs;omega)
 have he:rows.length=R:=by simp [rows,TwoTableRead.sourceRows]
 rw [he] at hb
 have hh:=Nat.mul_le_mul_right (2*rowSize p+3) hR
 change (TwoTableRead.tableWire rows).length≤tableSize p
 simp only [TwoTableRead.tableWire,tableSize,List.length_append,List.length_singleton]
 omega

theorem request_bound {R r N:ℕ} (T:TwoTable R r N) (p:ℕ) (hR:R≤p) (hr:r≤p) (hN:N≤p):
 (Recount.recountWire (Recount.sourceRequests (GreedyBox.canonicalOrder twoOrder) (directIncidence T))).length≤requestSize p:=by
 rw [←targetWords_exact]
 have cells:∀a:Fin r,∀s∈rowWords T a,s.length≤3*p+6:=by
   intro a s hs
   obtain ⟨x,rfl⟩:=List.mem_ofFn.mp hs
   have hx:=x.isLt
   have hy: (T.F x a emptyMiddle).val<N:=(T.F x a emptyMiddle).isLt
   simp [DirectCellWire.word,Recount.cellWire,Recount.addrWire]
   omega
 have blocks:∀s∈targetWords T,s.length≤p*(3*p+6)+2:=by
   intro s hs
   obtain ⟨a,rfl⟩:=List.mem_ofFn.mp hs
   have H:=flat_length_bound (rowWords T a) id (3*p+6) (cells a)
   rw [show (rowWords T a).length=R by simp [rowWords]] at H
   have hh:=Nat.mul_le_mul_right (3*p+6) hR
   change (true::((rowWords T a).flatten++[false])).length≤_
   simpa only [List.length_cons,List.length_append,List.length_singleton,List.length_nil] using (show (rowWords T a).flatten.length+1+1≤p*(3*p+6)+2 by
      simp only [List.flatMap_def,List.map_id] at H
      omega)
 have H:=flat_length_bound (targetWords T) id (p*(3*p+6)+2) blocks
 rw [show (targetWords T).length=r by simp [targetWords]] at H
 have hh:=Nat.mul_le_mul_right (p*(3*p+6)+2) hr
 simp only [List.flatMap_def,List.map_id] at H
 simp only [requestSize,List.length_append,List.length_singleton]
 omega

theorem cellClock_mono {R R' N N' L L':ℕ} (hR:R≤R') (hN:N≤N') (hL:L≤L'):
 DirectTableCell.clock R N L≤DirectTableCell.clock R' N' L':=by
 unfold DirectTableCell.clock
 omega

theorem clock_mono {R R' r r' N N' L L':ℕ} (hR:R≤R') (hr:r≤r') (hN:N≤N') (hL:L≤L'):
 clock R r N L≤clock R' r' N' L':=by
 unfold clock blockClock rowClock
 gcongr
 exact cellClock_mono hR hN hL

def clockP (p:ℕ):ℕ:=clock p p p (tableSize p)
def inputP (p:ℕ):ℕ:=inputSize p p (tableSize p)
theorem encoded_source_compact_one_tape {R r N:ℕ} (T:TwoTable R r N) (p:ℕ)
 (hR:R≤p) (hr:r≤p) (hN:N≤p):
 let tab:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
 let out:=Recount.recountWire (Recount.sourceRequests (GreedyBox.canonicalOrder twoOrder) (directIncidence T))
 ∃z:TapeCfg Alphabet Phase Register,∃n≤SingletonTape.ordinaryClock (inputP p) (clockP p) 4,
 TrCfg (output tab R out) z ∧
 Ticks (TM1.step (tr DirectRequestLoop.machine)) n (packedTape (inputP p) (input tab R r)) z:=by
 intro tab out
 have ht:=table_bound T p hR hr hN
 obtain ⟨k,hk,h⟩:=encoded_source T
 have hclock:clock R r N tab.length≤clockP p:=clock_mono hR hr hN ht
 have hsize:inputSize R r tab.length≤ inputP p:=by unfold inputP inputSize; change tab.length≤tableSize p at ht;omega
 have hBound:Bounded (input tab R r).stk (inputP p):=fun j=>(input_bound tab R r j).trans hsize
 exact SingletonTape.translated DirectRequestLoop.machine _ _ _ k _ 4 hBound (hk.trans hclock) stack_calls h
end SharpSparseBases.Algorithm.Binary.DirectRequestLoop
