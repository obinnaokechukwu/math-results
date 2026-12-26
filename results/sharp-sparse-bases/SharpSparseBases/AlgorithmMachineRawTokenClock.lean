module
public import SharpSparseBases.AlgorithmMachineRawTokenStream

/-! Actual standard-machine time for conditional-support expansion,
polynomial in raw unary prefix length, alphabet cardinality and
remaining draw count, not in an externally expanded support stream. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawTokenStream
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
instance : Inhabited Phase:=⟨.prefix⟩
private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support : ∃ S,TM1.Supports (tr machine) S := by
  have h : TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩
def inputLen (pre : List ℕ) (N l : ℕ) : ℕ:=(prefixWire pre).length+N+l
theorem input_bound (pre : List ℕ) (N l : ℕ) : Bounded (input pre N l).stk (inputLen pre N l) := by
  intro k;cases k <;> simp [input,cfg,owners,inputLen,RowLookup.tokens] <;> omega

theorem token_length (j : ℕ) : (tokenWire j).length=j+2:=by simp [tokenWire,Recount.addrWire]
theorem fixedPrice_length (pre : List ℕ) : fixedPrice pre+1=(prefixWire pre).length := by
  induction pre with
  | nil=>rfl
  | cons j pre ih=>
    simp only [fixedPrice,List.map_cons,List.sum_cons,prefixWire,List.flatMap_cons,List.length_append,token_length] at *
    omega
theorem colPrice_bound (j n : ℕ) : colPrice j n≤n*(2*(j+n)+3) := by
  induction n generalizing j with
  | zero=>simp [colPrice]
  | succ n ih=>
    have h:=ih (j+1)
    rw [show j+1+n=j+(n+1) by omega] at h
    change 2*j+3+colPrice (j+1) n≤_
    rw [Nat.add_mul,Nat.one_mul]
    omega
theorem fixed_wire_length (pre : List ℕ) :
    ((pre.map fun x=>[x]).flatMap supportWire).length=fixedPrice pre+2*pre.length := by
  induction pre with
  | nil=>rfl
  | cons j pre ih=>
    simp only [List.map_cons,List.flatMap_cons,List.length_append,List.length_cons,fixedPrice,List.sum_cons] at *
    have hj : (supportWire [j]).length=j+4:=by simp [supportWire,token_length]
    omega
theorem pre_count_bound (pre : List ℕ) : pre.length≤(prefixWire pre).length := by
  induction pre with
  | nil=>simp [prefixWire]
  | cons j pre ih=>simp [prefixWire,List.flatMap_cons,token_length] at *;omega
theorem range_wire_bound (j n : ℕ) :
    ((List.range' j n).flatMap tokenWire).length≤n*(j+n+2) := by
  induction n generalizing j with
  | zero=>simp
  | succ n ih=>
    have h:=ih (j+1)
    rw [show j+1+n=j+(n+1) by omega] at h
    simp only [List.range'_succ,List.flatMap_cons,List.length_append,token_length]
    rw [Nat.add_mul,Nat.one_mul]
    omega
theorem wire_length_bound (pre : List ℕ) (N l : ℕ) :
    (wire pre N l).length≤3*(prefixWire pre).length+l*(N*(N+2)+2)+1 := by
  have hf:=fixed_wire_length pre
  have hP:=fixedPrice_length pre
  have hc:=pre_count_bound pre
  have hr:=range_wire_bound 0 N
  simp only [Nat.zero_add] at hr
  have hr' : (supportWire (List.range N)).length≤N*(N+2)+2 := by
    simp only [supportWire,List.length_cons,List.length_append,List.range_eq_range',List.length_nil]
    omega
  have hl:=Nat.mul_le_mul_left l hr'
  have hRlen : ((List.replicate l (List.range N)).flatMap supportWire).length=l*(supportWire (List.range N)).length := by
    induction l with
    | zero=>simp
    | succ l ih=>simp [List.replicate_succ,List.flatMap_cons,Nat.succ_mul,Nat.add_comm]
  have he : (wire pre N l).length=
      ((pre.map fun x=>[x]).flatMap supportWire).length+l*(supportWire (List.range N)).length+1 := by
    simp only [wire,supportLists,List.flatMap_append,List.length_append,List.length_singleton,hRlen]
  rw [he,hf]
  omega
def majorant (P N l : ℕ) : ℕ:=
  2*P+2+l*(3*N+N*(2*N+3)+5)+(3*P+l*(N*(N+2)+2)+1)+3
theorem totalPrice_bound (pre : List ℕ) (N l : ℕ) :
    totalPrice pre N l≤majorant (prefixWire pre).length N l := by
  have hf:=fixedPrice_length pre
  have hc:=colPrice_bound 0 N
  simp only [Nat.zero_add] at hc
  have hs : slotPrice N≤3*N+N*(2*N+3)+5:=by unfold slotPrice;omega
  have hl:=Nat.mul_le_mul_left l hs
  have hw:=wire_length_bound pre N l
  unfold totalPrice prePrice majorant
  omega
def tapeClock (P N l : ℕ) : ℕ:=
  let T:=majorant P N l
  T*(1+4*(2*(P+N+l+4*T)+3))
theorem encoded_one_tape (pre : List ℕ) (N l : ℕ) :
    ∃ z : TapeCfg Alphabet Phase Reg,∃ t≤tapeClock (prefixWire pre).length N l,
      TrCfg (output pre N l) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputLen pre N l) (input pre N l)) z := by
  have h:=encoded_stream pre N l
  have hB:=input_bound pre N l
  obtain ⟨z,t,ht,hr,hT⟩:=translate_run machine h (packedTape_related _ _ hB) _ 4 hB stack_calls
  have hbound:=totalPrice_bound pre N l
  refine ⟨z,t,ht.trans ?_,hr,hT⟩
  unfold tapeClock inputLen
  exact Nat.mul_le_mul hbound (by omega)
end SharpSparseBases.Algorithm.Binary.RawTokenStream
