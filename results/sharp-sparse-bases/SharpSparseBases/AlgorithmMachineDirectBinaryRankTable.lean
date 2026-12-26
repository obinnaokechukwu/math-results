module
public import SharpSparseBases.AlgorithmMachineDirectBinaryRankFields
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DirectBinaryRank
open Turing ConditionalTM2
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false in
theorem rankStart (tail:List Bool) (hs:Fin 3→List Bool) (rr tr out:List Bool) (v:Register):
 TM2.step machine (clean (some .rank) v (true::tail) hs rr tr out)=
 some (clean (some (.rankNat (.field (.length true)))) none tail hs (true::rr) tr out):=by
 simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,clean,raw,Function.update]
 all_goals funext j;cases j <;> try rfl
 all_goals rename_i k;cases k <;> try rfl
 all_goals rename_i k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
theorem rankEnd (tail:List Bool) (hs:Fin 3→List Bool) (rr tr out:List Bool) (v:Register):
 TM2.step machine (clean (some .rank) v (false::tail) hs rr tr out)=
 some (clean (some .rowEmit) (some false) tail hs (false::rr) tr out):=by
 simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,clean,raw,Function.update]
 all_goals funext j;cases j <;> try rfl
 all_goals rename_i k;cases k <;> try rfl
 all_goals rename_i k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem emitStep (B:ℕ) (tail:List Bool) (hs:Fin 3→List Bool) (rr tr out:List Bool) (v:Register):
 TM2.step machine (cfg (some .emit) v tail (true::List.replicate B true) hs rr tr out)=
 some (cfg (some .emit) (some true) tail (List.replicate B true) hs (false::rr) tr out):=by
 simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,count,Function.update]
 all_goals funext j;cases j <;> try rfl
 all_goals rename_i k;cases k <;> try rfl
 all_goals rename_i k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem emitEnd (tail:List Bool) (hs:Fin 3→List Bool) (rr tr out:List Bool) (v:Register):
 TM2.step machine (cfg (some .emit) v tail [] hs rr tr out)=
 some (clean (some .rank) none tail hs (true::rr) tr out):=by
 simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,clean,count,Function.update]
 all_goals funext j;cases j <;> try rfl
 all_goals rename_i k;cases k <;> try rfl
 all_goals rename_i k;cases k <;> rfl
theorem emitRun (x:ℕ) (tail:List Bool) (hs:Fin 3→List Bool) (rr tr out:List Bool) (v:Register):
 Ticks (TM2.step machine) (x+1) (cfg (some .emit) v tail (List.replicate x true) hs rr tr out)
 (clean (some .rank) none tail hs (true::(List.replicate x false++rr)) tr out):=by
 induction x generalizing rr v with
 | zero=>exact ticks_one (emitEnd tail hs rr tr out v)
 | succ x ih=>
   have h:=ticks_join (ticks_one (emitStep x tail hs rr tr out v)) (ih (false::rr) (some true))
   have e:List.replicate x false++false::rr=List.replicate (x+1) false++rr:=by rw [List.replicate_succ',List.append_assoc];rfl
   rw [e] at h
   simpa [List.replicate_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

def rankWire (xs:List ℕ):List Bool:=xs.flatMap (fun n=>true::FieldParse.wire (RawPadding.compactWord n))++[false]
def binaryTable (rows:List (List ℕ)):List Bool:=rows.flatMap (fun r=>true::rankWire r)++[false]
def unaryRows (rows:List (List ℕ)):List (List Bool):=rows.map PrefixRankAppend.wire
def unaryTable (rows:List (List ℕ)):List Bool:=TwoTableRead.tableWire (unaryRows rows)
def rankFit (P:ℕ) (xs:List ℕ):Prop:=∀x∈xs,x≤P
def tableFit (P:ℕ) (rows:List (List ℕ)):Prop:=∀xs∈rows,rankFit P xs

theorem rankFieldRun (x P:ℕ) (h:x≤P) (tail:List Bool) (hs:Fin 3→List Bool) (rr tr out:List Bool) (v:Register):
 ∃n≤unitClock P*(FieldParse.wire (RawPadding.compactWord x)).length,Ticks (TM2.step machine) n
 (clean (some .rank) v (true::(FieldParse.wire (RawPadding.compactWord x)++tail)) hs rr tr out)
 (clean (some .rank) none tail hs ((Recount.addrWire x).reverse++rr) tr out):=by
 have h1:=ticks_one (rankStart (FieldParse.wire (RawPadding.compactWord x)++tail) hs rr tr out v)
 obtain ⟨n,hn,h2⟩:=natRun Phase.rankNat (fun _=>.emit) (fun _=>rfl) x tail hs (true::rr) tr out none
 have h3:=emitRun x tail hs (true::rr) tr out none
 have e:true::(List.replicate x false++true::rr)=(Recount.addrWire x).reverse++rr:=by
   simp [Recount.addrWire,List.reverse_cons,List.reverse_append,List.append_assoc]
 rw [e] at h3
 exact ⟨_,(show 1+n+(x+1)≤DirectFieldNat.clock x+(x+2) by omega).trans (natClock_le x P h),ticks_join (ticks_join h1 h2) h3⟩

theorem rank_wire_cons (x:ℕ) (xs:List ℕ):
 rankWire (x::xs)=(true::FieldParse.wire (RawPadding.compactWord x))++rankWire xs:=by
 simp [rankWire,List.flatMap_cons,List.append_assoc]
theorem rankRun (P:ℕ) (xs:List ℕ) (tail:List Bool) (hs:Fin 3→List Bool) (rr tr out:List Bool) (h:rankFit P xs) (v:Register):
 ∃n≤unitClock P*(rankWire xs).length,Ticks (TM2.step machine) n
 (clean (some .rank) v (rankWire xs++tail) hs rr tr out)
 (clean (some .rowEmit) (some false) tail hs ((PrefixRankAppend.wire xs).reverse++rr) tr out):=by
 induction xs generalizing rr v with
 | nil=>exact ⟨1,by simp [rankWire,unitClock],ticks_one (rankEnd tail hs rr tr out v)⟩
 | cons x xs ih=>
   obtain ⟨n,hn,h1⟩:=rankFieldRun x P (h x (by simp)) (rankWire xs++tail) hs rr tr out v
   obtain ⟨m,hm,h2⟩:=ih ((Recount.addrWire x).reverse++rr) (fun y hy=>h y (by simp [hy])) none
   rw [rank_wire_cons]
   have e:(PrefixRankAppend.wire (x::xs)).reverse++rr=(PrefixRankAppend.wire xs).reverse++((Recount.addrWire x).reverse++rr):=by
     simp [PrefixRankAppend.wire,List.reverse_append,List.append_assoc]
   rw [e]
   refine ⟨_,?_,by simpa [List.append_assoc] using ticks_join h1 h2⟩
   simp only [List.length_append,List.length_cons,Nat.mul_add]
   omega

set_option linter.unusedSimpArgs false in
theorem rowEmitStep (tail:List Bool) (hs:Fin 3→List Bool) (rr tr out:List Bool) (b:Bool) (v:Register):
 TM2.step machine (clean (some .rowEmit) v tail hs (b::rr) tr out)=
 some (clean (some .rowEmit) (some b) tail hs rr (b::true::tr) out):=by
 simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,clean,Function.update]
 all_goals funext j;cases j <;> try rfl
 all_goals rename_i k;cases k <;> try rfl
 all_goals rename_i k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem rowEmitEnd (tail:List Bool) (hs:Fin 3→List Bool) (tr out:List Bool) (v:Register):
 TM2.step machine (clean (some .rowEmit) v tail hs [] tr out)=
 some (clean (some .row) none tail hs [] (false::false::tr) out):=by
 simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,clean,Function.update]
 all_goals funext j;cases j <;> try rfl
 all_goals rename_i k;cases k <;> try rfl
 all_goals rename_i k;cases k <;> rfl
theorem rowEmitRun (tail:List Bool) (hs:Fin 3→List Bool) (rr tr out:List Bool) (v:Register):
 Ticks (TM2.step machine) (rr.length+1)
 (clean (some .rowEmit) v tail hs rr tr out)
 (clean (some .row) none tail hs [] ((CoeffLoad.bitField rr++[false]).reverse++tr) out):=by
 induction rr generalizing tr v with
 | nil=>exact ticks_one (rowEmitEnd tail hs tr out v)
 | cons b rr ih=>
   simpa [CoeffLoad.bitField,List.reverse_cons,List.reverse_append,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
    ticks_join (ticks_one (rowEmitStep tail hs rr tr out b v)) (ih (b::true::tr) (some b))

set_option linter.unusedSimpArgs false in
theorem rowStart (tail:List Bool) (hs:Fin 3→List Bool) (tr out:List Bool) (v:Register):
 TM2.step machine (clean (some .row) v (true::tail) hs [] tr out)=
 some (clean (some .rank) (some true) tail hs [] (true::tr) out):=by
 simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,clean,raw,Function.update]
 all_goals funext j;cases j <;> try rfl
 all_goals rename_i k;cases k <;> try rfl
 all_goals rename_i k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
theorem rowEnd (tail:List Bool) (hs:Fin 3→List Bool) (tr out:List Bool) (v:Register):
 TM2.step machine (clean (some .row) v (false::tail) hs [] tr out)=
 some (clean (some .drain) (some false) tail hs [] (false::tr) out):=by
 simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,clean,raw,Function.update]
 all_goals funext j;cases j <;> try rfl
 all_goals rename_i k;cases k <;> try rfl
 all_goals rename_i k;cases k <;> rfl

theorem unary_row_bound (P:ℕ) (xs:List ℕ) (h:rankFit P xs):
 (PrefixRankAppend.wire xs).length≤(P+3)*(rankWire xs).length:=by
 induction xs with
 | nil=>simp [PrefixRankAppend.wire,rankWire]
 | cons x xs ih=>
   have h1:=h x (by simp)
   have h2:=ih (fun y hy=>h y (by simp [hy]))
   have e:(PrefixRankAppend.wire (x::xs)).length=x+2+(PrefixRankAppend.wire xs).length:=by
     simp [PrefixRankAppend.wire,Recount.addrWire,List.length_flatMap];omega
   rw [e,rank_wire_cons,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_add,Nat.mul_one]
   omega

def tableClock (P:ℕ):ℕ:=unitClock P+P+6
theorem rowRun (P:ℕ) (xs:List ℕ) (tail:List Bool) (hs:Fin 3→List Bool) (tr out:List Bool) (h:rankFit P xs) (v:Register):
 ∃n≤tableClock P*(true::rankWire xs).length,Ticks (TM2.step machine) n
 (clean (some .row) v (true::(rankWire xs++tail)) hs [] tr out)
 (clean (some .row) none tail hs [] ((TwoTableRead.rowRecord (PrefixRankAppend.wire xs)).reverse++tr) out):=by
 have h1:=ticks_one (rowStart (rankWire xs++tail) hs tr out v)
 obtain ⟨n,hn,h2⟩:=rankRun P xs tail hs [] (true::tr) out h (some true)
 simp only [List.append_nil] at h2
 have h3:=rowEmitRun tail hs (PrefixRankAppend.wire xs).reverse (true::tr) out (some false)
 have e:(CoeffLoad.bitField (PrefixRankAppend.wire xs).reverse++[false]).reverse++true::tr=
    (TwoTableRead.rowRecord (PrefixRankAppend.wire xs)).reverse++tr:=by
   simp [TwoTableRead.rowRecord,CompactRecord.record,CoeffLoad.bitField,List.reverse_cons,List.reverse_append,List.append_assoc]
 rw [e] at h3
 have hlen:=unary_row_bound P xs h
 have H:=ticks_join (ticks_join h1 h2) h3
 refine ⟨_,?_,H⟩
 simp only [List.length_cons,List.length_reverse,Nat.mul_add,Nat.mul_one,tableClock,Nat.add_mul] at *
 omega

theorem binary_table_cons (r:List ℕ) (rows:List (List ℕ)):
 binaryTable (r::rows)=(true::rankWire r)++binaryTable rows:=by simp [binaryTable,List.flatMap_cons,List.append_assoc]
theorem unary_table_cons (r:List ℕ) (rows:List (List ℕ)):
 unaryTable (r::rows)=TwoTableRead.rowRecord (PrefixRankAppend.wire r)++unaryTable rows:=by
 simp [unaryTable,unaryRows,TwoTableRead.tableWire,List.flatMap_cons,List.append_assoc]
theorem tablesRun (P:ℕ) (rows:List (List ℕ)) (tail:List Bool) (hs:Fin 3→List Bool) (tr out:List Bool) (h:tableFit P rows) (v:Register):
 ∃n≤tableClock P*(binaryTable rows).length,Ticks (TM2.step machine) n
 (clean (some .row) v (binaryTable rows++tail) hs [] tr out)
 (clean (some .drain) (some false) tail hs [] ((unaryTable rows).reverse++tr) out):=by
 induction rows generalizing tr v with
 | nil=>exact ⟨1,by simp [binaryTable,tableClock,unitClock],ticks_one (rowEnd tail hs tr out v)⟩
 | cons r rows ih=>
   obtain ⟨n,hn,h1⟩:=rowRun P r (binaryTable rows++tail) hs tr out (h r (by simp)) v
   obtain ⟨m,hm,h2⟩:=ih ((TwoTableRead.rowRecord (PrefixRankAppend.wire r)).reverse++tr) (fun x hx=>h x (by simp [hx])) none
   rw [binary_table_cons,unary_table_cons,List.reverse_append,List.append_assoc]
   refine ⟨_,?_,by simpa [List.append_assoc] using ticks_join h1 h2⟩
   rw [List.length_append,Nat.mul_add]
   omega

end SharpSparseBases.Algorithm.Binary.DirectBinaryRank
