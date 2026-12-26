module
public import SharpSparseBases.AlgorithmMachineCompactPadLoops
public import SharpSparseBases.AlgorithmMachinePadWord
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactPad
open Turing Turing.TM2to1 CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
variable {K:ℕ}

theorem fill_compact (w n:ℕ) (h:(RawPadding.compactWord n).length≤w):fill w (RawPadding.compactWord n)=bits w n:=by
 rw [RawPadding.compactWord_length] at h
 have hx:n<2^(Nat.log 2 n+1):=Nat.lt_pow_succ_log_self (by decide) n
 have H:=PadWord.bits_pad (Nat.log 2 n+1) (w-(Nat.log 2 n+1)) n hx
 rw [show Nat.log 2 n+1+(w-(Nat.log 2 n+1))=w by omega] at H
 simpa [fill,RawPadding.compactWord,RawPadding.compactWord_length,bits_length] using H.symm
def sourceHeader (xs:Fin K→ℕ):Fin K→List Bool:=RawPadding.compactWord∘xs
def sourceInput (xs:Fin K→ℕ) (qs:List Recount.Request):List Bool:=compactStream (sourceHeader xs) (RawPadding.compactRequests qs)
def paddedInput (w:ℕ) (xs:Fin K→ℕ) (qs:List Recount.Request):List Bool:=
 headerWire (fun i=>bits w (xs i)) 0++SparseRepresentatives.inputWire (SparseExpand.encodeBinary w qs)
theorem padded_source_header (w:ℕ) (xs:Fin K→ℕ) (h:∀i,(RawPadding.compactWord (xs i)).length≤w):
 padFields w (sourceHeader xs)=fun i=>bits w (xs i):=funext fun i=>fill_compact w (xs i) (h i)

theorem fit_compact_requests (w:ℕ) (qs:List Recount.Request)
 (h:∀r∈qs,∀c∈r,∀x∈c,(RawPadding.compactWord x).length≤w):
 fitRequests w (RawPadding.compactRequests qs):=by
 intro r hr
 obtain ⟨rr,hm,rfl⟩:=List.mem_map.mp hr
 intro c hc
 obtain ⟨cc,hc',rfl⟩:=List.mem_map.mp hc
 intro x hx
 obtain ⟨xx,hm',rfl⟩:=List.mem_map.mp hx
 exact h rr hm cc hc' xx hm'

theorem padded_source_requests (w:ℕ) (qs:List Recount.Request)
 (h:∀r∈qs,∀c∈r,∀x∈c,(RawPadding.compactWord x).length≤w):
 padRequests w (RawPadding.compactRequests qs)=SparseExpand.encodeBinary w qs:=by
 unfold padRequests RawPadding.compactRequests SparseExpand.encodeBinary
 rw [List.map_map]
 apply List.map_congr_left
 intro r hr
 unfold padRequest
 simp only [Function.comp_apply]
 rw [List.map_map]
 apply List.map_congr_left
 intro c hc
 unfold padCell
 simp only [Function.comp_apply]
 rw [List.map_map]
 apply List.map_congr_left
 intro x hx
 change fill w (RawPadding.compactWord x)=bits w x
 exact fill_compact w x (h r hr c hc x hx)

theorem padded_source_exact (w:ℕ) (xs:Fin K→ℕ) (qs:List Recount.Request)
 (hh:∀i,(RawPadding.compactWord (xs i)).length≤w)
 (hq:∀r∈qs,∀c∈r,∀x∈c,(RawPadding.compactWord x).length≤w):
 paddedStream w (sourceHeader xs) (RawPadding.compactRequests qs)=paddedInput w xs qs:=by
 unfold paddedStream paddedInput
 rw [padded_source_header w xs hh,padded_source_requests w qs hq]

theorem source_header_count (xs:Fin K→ℕ):
 K≤(headerWire (sourceHeader xs) 0).length:=by
 unfold headerWire RawHeader.wireFrom RawHeader.pending
 simp only [List.drop_zero]
 have H (l:List (List Bool)):l.length≤(l.flatMap FieldParse.wire).length:=by
   induction l with
   | nil=>simp
   | cons a as ih=>simp [FieldParse.wire,List.length_flatMap] at *;omega
 simpa using H (List.ofFn (sourceHeader xs))

theorem source_padded_bound (w:ℕ) (xs:Fin K→ℕ) (qs:List Recount.Request):
 (paddedInput w xs qs).length≤RawPadding.factor w*(sourceInput xs qs).length:=by
 have h:=RawPadding.header_list_bound w (List.ofFn xs)
 have e1:((List.ofFn xs).map (bits w)).flatMap FieldParse.wire=headerWire (fun i=>bits w (xs i)) 0:=by
   simp [headerWire,RawHeader.wireFrom,RawHeader.pending,List.map_ofFn,Function.comp_def]
 have e2:((List.ofFn xs).map RawPadding.compactWord).flatMap FieldParse.wire=headerWire (sourceHeader xs) 0:=by
   simp [headerWire,RawHeader.wireFrom,RawHeader.pending,List.map_ofFn,sourceHeader]
 rw [e1,e2] at h
 have h2:=RawPadding.wire_bound w qs
 unfold paddedInput sourceInput compactStream
 simp only [List.length_append,Nat.mul_add]
 omega
def sourceClock (w S:ℕ):ℕ:=(unitClock w+RawPadding.factor w)*S+2
theorem source_price (w:ℕ) (xs:Fin K→ℕ) (qs:List Recount.Request)
 (hh:∀i,(RawPadding.compactWord (xs i)).length≤w)
 (hq:∀r∈qs,∀c∈r,∀x∈c,(RawPadding.compactWord x).length≤w):
 price w (sourceHeader xs) (RawPadding.compactRequests qs)≤sourceClock w (sourceInput xs qs).length:=by
 have h1:=source_header_count xs
 have h2:=source_padded_bound w xs qs
 have h3:=Nat.mul_le_mul h1 (show 4*w+5≤unitClock w by unfold unitClock;omega)
 unfold price sourceClock
 rw [padded_source_exact w xs qs hh hq]
 change _≤(unitClock w+RawPadding.factor w)*((headerWire (sourceHeader xs) 0++SparseRepresentatives.inputWire (RawPadding.compactRequests qs)).length)+2
 change _≤RawPadding.factor w*((headerWire (sourceHeader xs) 0++SparseRepresentatives.inputWire (RawPadding.compactRequests qs)).length) at h2
 have h4:K*(4*w+5)≤unitClock w*(headerWire (sourceHeader xs) 0).length:=h3.trans_eq (Nat.mul_comm _ _)
 simp only [List.length_append,Nat.add_mul,Nat.mul_add] at h2 h4 ⊢
 omega

theorem encoded_source (w:ℕ) (xs:Fin K→ℕ) (qs:List Recount.Request)
 (hh:∀i,(RawPadding.compactWord (xs i)).length≤w)
 (hq:∀r∈qs,∀c∈r,∀x∈c,(RawPadding.compactWord x).length≤w):
 ∃n≤sourceClock w (sourceInput xs qs).length,Ticks (TM2.step machine) n
  (input K w (sourceInput xs qs)) (output K w (paddedInput w xs qs)):=by
 obtain ⟨n,hn,h⟩:=encoded w (sourceHeader xs) (RawPadding.compactRequests qs) hh (fit_compact_requests w qs hq)
 rw [padded_source_exact w xs qs hh hq] at h
 exact ⟨n,hn.trans (source_price w xs qs hh hq),h⟩

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
theorem input_bound (w:ℕ) (raw:List Bool):Bounded (input K w raw).stk (w+raw.length):=by
 intro j;cases j <;> simp [input,clean,cfg,owners] <;> omega
theorem finite_support (K:ℕ):∃S,TM1.Supports (tr (@machine K)) S:=SingletonTape.finite_support _
theorem encoded_source_one_tape (w:ℕ) (xs:Fin K→ℕ) (qs:List Recount.Request)
 (hh:∀i,(RawPadding.compactWord (xs i)).length≤w)
 (hq:∀r∈qs,∀c∈r,∀x∈c,(RawPadding.compactWord x).length≤w):
 ∃z:TapeCfg Alphabet (Phase K) Register,∃n≤SingletonTape.ordinaryClock (w+(sourceInput xs qs).length) (sourceClock w (sourceInput xs qs).length) 4,
 TrCfg (output K w (paddedInput w xs qs)) z ∧
 Ticks (TM1.step (tr machine)) n (packedTape (w+(sourceInput xs qs).length) (input K w (sourceInput xs qs))) z:=by
 obtain ⟨n,hn,h⟩:=encoded_source w xs qs hh hq
 exact SingletonTape.translated machine _ _ _ n _ 4 (input_bound w _) hn stack_calls h
end SharpSparseBases.Algorithm.Binary.CompactPad
