module
public import SharpSparseBases.AlgorithmMachineDirectBinaryRankTable
public import SharpSparseBases.AlgorithmMachineDirectRequestBound
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DirectBinaryRank
open Turing Turing.TM2to1 CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
open SharpSparseBases.Algorithm PivotAttemptCycle

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
theorem drainStep (raw:List Bool) (hs:Fin 3→List Bool) (tr out:List Bool) (b:Bool) (v:Register):
 TM2.step machine (clean (some .drain) v raw hs [] (b::tr) out)=
 some (clean (some .drain) (some b) raw hs [] tr (b::out)):=by
 simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,clean,Function.update]
 all_goals funext j;cases j <;> try rfl
 all_goals rename_i k;cases k <;> try rfl
 all_goals rename_i k;cases k <;> rfl
theorem drainEnd (raw:List Bool) (hs:Fin 3→List Bool) (out:List Bool) (v:Register):
 TM2.step machine (clean (some .drain) v raw hs [] [] out)=
 some (clean (some .done) none raw hs [] [] out):=by
 simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,clean,Function.update]
theorem drainRun (raw:List Bool) (hs:Fin 3→List Bool) (tr out:List Bool) (v:Register):
 Ticks (TM2.step machine) (tr.length+1)
 (clean (some .drain) v raw hs [] tr out)
 (clean (some .done) none raw hs [] [] (tr.reverse++out)):=by
 induction tr generalizing out v with
 | nil=>exact ticks_one (drainEnd raw hs out v)
 | cons b bs ih=>
   simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
     ticks_join (ticks_one (drainStep raw hs bs out b v)) (ih (b::out) (some b))

theorem rankWire_pos (xs:List ℕ):0<(rankWire xs).length:=by simp [rankWire]
theorem explicit_rows_bound (rows:List (List ℕ)):rows.length≤(binaryTable rows).length:=by
 induction rows with
 | nil=>simp [binaryTable]
 | cons r rs ih=>rw [binary_table_cons,List.length_append,List.length_cons,List.length_cons];omega

def unaryFactor (P:ℕ):ℕ:=2*(P+3)+3
theorem unary_table_bound (P:ℕ) (rows:List (List ℕ)) (h:tableFit P rows):
 (unaryTable rows).length≤unaryFactor P*(binaryTable rows).length:=by
 induction rows with
 | nil=>simp [unaryTable,unaryRows,TwoTableRead.tableWire,binaryTable,unaryFactor]
 | cons r rs ih=>
   have h1:=unary_row_bound P r (h r (by simp))
   have h2:=ih (fun q hq=>h q (by simp [hq]))
   have h3:=rankWire_pos r
   have h4:=Nat.mul_le_mul_left 3 h3
   rw [Nat.mul_one] at h4
   rw [unary_table_cons,binary_table_cons,List.length_append,List.length_append,TwoTableRead.row_record_length,List.length_cons,Nat.mul_add]
   have H:2*((PrefixRankAppend.wire r).length)+3≤unaryFactor P*(rankWire r).length:=by
     unfold unaryFactor
     rw [Nat.add_mul,Nat.mul_assoc]
     omega
   rw [Nat.mul_add,Nat.mul_one]
   omega

def compactInput (N r x:ℕ) (rows:List (List ℕ)):List Bool:=headerWire N r x++binaryTable rows
def sourceClock (P S:ℕ):ℕ:=(tableClock P+unaryFactor P)*S+2
theorem encoded_raw (N r x P:ℕ) (rows:List (List ℕ)) (hN:N≤P) (hr:r≤P) (hx:x≤P) (hf:tableFit P rows):
 ∃n≤sourceClock P (compactInput N r x rows).length,Ticks (TM2.step machine) n
 (input (compactInput N r x rows)) (output (unaryTable rows) N r x):=by
 obtain ⟨n,hn,h1⟩:=headerRun N r x P hN hr hx (binaryTable rows)
 obtain ⟨m,hm,h2⟩:=tablesRun P rows [] (heads N r x) [] [] hf none
 simp only [List.append_nil] at h2
 have h3:=drainRun [] (heads N r x) (unaryTable rows).reverse [] (some false)
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h3
 have h4:Ticks (TM2.step machine) 1 (clean (some .done) none [] (heads N r x) [] [] (unaryTable rows))
   (output (unaryTable rows) N r x):=ticks_one rfl
 have H:=ticks_join (ticks_join (ticks_join h1 h2) h3) h4
 refine ⟨_,?_,H⟩
 have hu:=unary_table_bound P rows hf
 have hh:=Nat.mul_le_mul_right (headerWire N r x).length (show unitClock P≤tableClock P by unfold tableClock;omega)
 unfold sourceClock compactInput
 simp only [List.length_append,Nat.add_mul,Nat.mul_add]
 omega

def sourceRows {N r:ℕ} (T:TwoTable N r N):List (List ℕ):=List.ofFn fun x:Fin N=>TwoColumnSource.ranks (fun a=>T.F x a emptyMiddle)
theorem source_table_exact {N r:ℕ} (T:TwoTable N r N):
 unaryTable (sourceRows T)=TwoTableRead.tableWire (TwoTableRead.sourceRows T):=by
 simp [unaryTable,unaryRows,sourceRows,TwoTableRead.sourceRows,List.map_ofFn,Function.comp_def]
def sourceInput {N r:ℕ} (T:TwoTable N r N) (x:Fin N):List Bool:=compactInput N r x.val (sourceRows T)
theorem source_size_ge {N r:ℕ} (T:TwoTable N r N) (x:Fin N):N≤(sourceInput T x).length:=by
 have h:=explicit_rows_bound (sourceRows T)
 have he:(sourceRows T).length=N:=by simp [sourceRows]
 rw [he] at h
 simp [sourceInput,compactInput]
 omega
theorem source_fit {N r:ℕ} (T:TwoTable N r N) (P:ℕ) (hN:N≤P):
 tableFit P (sourceRows T):=by
 intro row hr y hy
 obtain ⟨x,rfl⟩:=List.mem_ofFn.mp hr
 change y∈(List.ofFn (fun a:Fin r=>T.F x a emptyMiddle)).map Fin.val at hy
 obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hy
 exact (Fin.isLt z).le.trans hN
def uniformClock (S:ℕ):ℕ:=sourceClock S S
theorem encoded_source {N r:ℕ} (T:TwoTable N r N) (x:Fin N) (hr:r≤N):
 ∃n≤uniformClock (sourceInput T x).length,Ticks (TM2.step machine) n
 (input (sourceInput T x)) (output (TwoTableRead.tableWire (TwoTableRead.sourceRows T)) N r x.val):=by
 let S:=(sourceInput T x).length
 have hN:N≤S:=source_size_ge T x
 obtain ⟨n,hn,h⟩:=encoded_raw N r x.val S (sourceRows T) hN (hr.trans hN) (x.isLt.le.trans hN) (source_fit T S hN)
 rw [source_table_exact] at h
 exact ⟨n,hn,h⟩

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem input_bound (raw:List Bool):Bounded (input raw).stk raw.length:=by
 intro j;cases j with
 | nat j=>cases j with
   | field j=>cases j <;> simp [input,clean,cfg,owners]
   | unary j=>cases j <;> simp [input,clean,cfg,owners]
 | _=>simp [input,clean,cfg,owners]
theorem finite_support:∃S,TM1.Supports (tr machine) S:=SingletonTape.finite_support _
theorem encoded_source_one_tape {N r:ℕ} (T:TwoTable N r N) (x:Fin N) (hr:r≤N):
 let raw:=sourceInput T x
 ∃z:TapeCfg Alphabet Phase Register,∃n≤SingletonTape.ordinaryClock raw.length (uniformClock raw.length) 3,
 TrCfg (output (TwoTableRead.tableWire (TwoTableRead.sourceRows T)) N r x.val) z ∧
 Ticks (TM1.step (tr machine)) n (packedTape raw.length (input raw)) z:=by
 intro raw
 obtain ⟨n,hn,h⟩:=encoded_source T x hr
 exact SingletonTape.translated machine _ _ _ n _ 3 (input_bound raw) hn stack_calls h
end SharpSparseBases.Algorithm.Binary.DirectBinaryRank
