module
public import SharpSparseBases.AlgorithmMachineRawSmallPrep
import Mathlib.Tactic

/-! Compact-to-padded raw binary encoding size. Uniform arithmetic width
is an input-representation choice, not an uncharged numerical output.
Every compact word is exact minimal positive binary width; the padded
serialization is at most (2w+3) times the actual compact serialization.
This gives polynomially equivalent encoding whenever the arithmetic
width is chosen polynomially in compact input length. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawPadding

def compactWord (n:ℕ):List Bool:=bits (Nat.log 2 n+1) n
theorem compactWord_value (n:ℕ):value (compactWord n)=n:=value_bits (Nat.lt_pow_succ_log_self (b:=2) (by decide) n)
theorem compactWord_length (n:ℕ):(compactWord n).length=Nat.log 2 n+1:=bits_length _ _
def compactRequests (qs:List Recount.Request):List SparseExpand.Request:=
  qs.map fun r=>r.map fun c=>c.map compactWord

def factor (w:ℕ):ℕ:=2*w+3
theorem factor_pos (w:ℕ):1≤factor w:=by unfold factor;omega

theorem cell_bound (w:ℕ) (xs:Recount.Cell):
    (SparseRepresentatives.cellWire (xs.map (bits w))).length≤factor w*(SparseRepresentatives.cellWire (xs.map compactWord)).length:=by
  induction xs with
  | nil=>simpa [SparseRepresentatives.cellWire] using factor_pos w
  | cons x xs ih=>
    have hp:(SparseRepresentatives.cellWire ((x::xs).map (bits w))).length=
        1+(CoeffLoad.bitField (bits w x)).length+(SparseRepresentatives.cellWire (xs.map (bits w))).length:=by
      simp [SparseRepresentatives.cellWire,List.length_flatMap];omega
    have hc:(SparseRepresentatives.cellWire ((x::xs).map compactWord)).length=
        1+(CoeffLoad.bitField (compactWord x)).length+(SparseRepresentatives.cellWire (xs.map compactWord)).length:=by
      simp [SparseRepresentatives.cellWire,List.length_flatMap];omega
    have hmul:=Nat.mul_le_mul_left (factor w) (show 1≤1+(CoeffLoad.bitField (compactWord x)).length by omega)
    simp only [Nat.mul_one] at hmul
    rw [hp,hc,Nat.mul_add,SparseExpand.bitField_length,bits_length]
    unfold factor at hmul ih ⊢
    omega

theorem request_bound (w:ℕ) (r:Recount.Request):
    (SparseRepresentatives.requestWire (r.map fun c=>c.map (bits w))).length≤
      factor w*(SparseRepresentatives.requestWire (r.map fun c=>c.map compactWord)).length:=by
  induction r with
  | nil=>simpa [SparseRepresentatives.requestWire] using factor_pos w
  | cons a as ih=>
    have hp:(SparseRepresentatives.requestWire ((a::as).map fun c=>c.map (bits w))).length=
        1+(SparseRepresentatives.cellWire (a.map (bits w))).length+
          (SparseRepresentatives.requestWire (as.map fun c=>c.map (bits w))).length:=by
      simp [SparseRepresentatives.requestWire,List.length_flatMap];omega
    have hc:(SparseRepresentatives.requestWire ((a::as).map fun c=>c.map compactWord)).length=
        1+(SparseRepresentatives.cellWire (a.map compactWord)).length+
          (SparseRepresentatives.requestWire (as.map fun c=>c.map compactWord)).length:=by
      simp [SparseRepresentatives.requestWire,List.length_flatMap];omega
    have h1:=cell_bound w a
    have h2:=factor_pos w
    rw [hp,hc,Nat.mul_add,Nat.mul_add,Nat.mul_one]
    omega

theorem wire_bound (w:ℕ) (qs:List Recount.Request):
    (SparseRepresentatives.inputWire (SparseExpand.encodeBinary w qs)).length≤
      factor w*(SparseRepresentatives.inputWire (compactRequests qs)).length:=by
  induction qs with
  | nil=>simpa [SparseRepresentatives.inputWire,SparseExpand.encodeBinary,compactRequests] using factor_pos w
  | cons r qs ih=>
    have hp:(SparseRepresentatives.inputWire (SparseExpand.encodeBinary w (r::qs))).length=
        1+(SparseRepresentatives.requestWire (r.map fun c=>c.map (bits w))).length+
          (SparseRepresentatives.inputWire (SparseExpand.encodeBinary w qs)).length:=by
      simp [SparseRepresentatives.inputWire,SparseExpand.encodeBinary,List.length_flatMap];omega
    have hc:(SparseRepresentatives.inputWire (compactRequests (r::qs))).length=
        1+(SparseRepresentatives.requestWire (r.map fun c=>c.map compactWord)).length+
          (SparseRepresentatives.inputWire (compactRequests qs)).length:=by
      simp [SparseRepresentatives.inputWire,compactRequests,List.length_flatMap];omega
    have h1:=request_bound w r
    have h2:=factor_pos w
    rw [hp,hc,Nat.mul_add,Nat.mul_add,Nat.mul_one]
    omega

def rawValues (N m:ℕ) (sizes:Fin h→ℕ):Fin (h+2)→ℕ:=Fin.cases N (Fin.cases m sizes)
def compactHeader (N m:ℕ) (sizes:Fin h→ℕ):Fin (h+2)→List Bool:=fun i=>compactWord (rawValues N m sizes i)
theorem paddedHeader_eq (w N m:ℕ) (sizes:Fin h→ℕ):
    RawSmallPrep.headerFields w N m sizes=fun i=>bits w (rawValues N m sizes i):=by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · rfl
  · refine Fin.cases ?_ (fun k=>?_) j <;> rfl

theorem header_list_bound (w:ℕ) (xs:List ℕ):
    ((xs.map (bits w)).flatMap FieldParse.wire).length≤
      factor w*((xs.map compactWord).flatMap FieldParse.wire).length:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    simp only [List.map_cons,List.flatMap_cons,List.length_append]
    have hp:(FieldParse.wire (bits w x)).length≤factor w:=by simp [FieldParse.wire,bits_length,factor];omega
    have hmul:=Nat.mul_le_mul_left (factor w) (show 1≤(FieldParse.wire (compactWord x)).length by simp [FieldParse.wire];omega)
    rw [Nat.mul_one] at hmul
    rw [Nat.mul_add]
    omega

theorem header_bound (w N m:ℕ) (sizes:Fin h→ℕ):
    (RawHeader.wireFrom (RawSmallPrep.headerFields w N m sizes) 0).length≤
      factor w*(RawHeader.wireFrom (compactHeader N m sizes) 0).length:=by
  unfold RawHeader.wireFrom RawHeader.pending compactHeader
  rw [paddedHeader_eq]
  simp only [List.drop_zero]
  have hp:List.ofFn (fun i=>bits w (rawValues N m sizes i))=(List.ofFn (rawValues N m sizes)).map (bits w):=by simp [List.map_ofFn,Function.comp_def]
  have hc:List.ofFn (fun i=>compactWord (rawValues N m sizes i))=(List.ofFn (rawValues N m sizes)).map compactWord:=by simp [List.map_ofFn,Function.comp_def]
  rw [hp,hc]
  exact header_list_bound w (List.ofFn (rawValues N m sizes))

def compactSize (N m:ℕ) (sizes:Fin h→ℕ) (qs:List Recount.Request):ℕ:=
  (RawHeader.wireFrom (compactHeader N m sizes) 0).length+(SparseRepresentatives.inputWire (compactRequests qs)).length

theorem padded_size_bound (w N m:ℕ) (sizes:Fin h→ℕ) (qs:List Recount.Request):
    RawSmallPrep.size w N m sizes (SparseExpand.encodeBinary w qs)≤factor w*compactSize N m sizes qs:=by
  have h1:=header_bound w N m sizes
  have h2:=wire_bound w qs
  unfold RawSmallPrep.size RawGuard.size compactSize
  rw [Nat.mul_add]
  omega

theorem polynomial_padding (P:ℕ→ℕ) (w N m:ℕ) (sizes:Fin h→ℕ) (qs:List Recount.Request)
    (hw:w≤P (compactSize N m sizes qs)):
    RawSmallPrep.size w N m sizes (SparseExpand.encodeBinary w qs)≤
      (2*P (compactSize N m sizes qs)+3)*compactSize N m sizes qs:=by
  exact (padded_size_bound w N m sizes qs).trans
    (Nat.mul_le_mul_right _ (by unfold factor;omega))

theorem compact_header_prefix (N m:ℕ) (sizes:Fin h→ℕ):
    RawHeader.wireFrom (compactHeader N m sizes) 0=
      FieldParse.wire (compactWord N)++FieldParse.wire (compactWord m)++RawHeader.wireFrom (compactHeader N m sizes) 2:=by
  have h0:=RawHeader.pending_step (compactHeader N m sizes) 0 (by omega)
  have h1:=RawHeader.pending_step (compactHeader N m sizes) 1 (by omega)
  have e0:RawHeader.wireFrom (compactHeader N m sizes) 0=FieldParse.wire (compactWord N)++RawHeader.wireFrom (compactHeader N m sizes) 1:=by
    rw [RawHeader.wireFrom,h0];rfl
  have e1:RawHeader.wireFrom (compactHeader N m sizes) 1=FieldParse.wire (compactWord m)++RawHeader.wireFrom (compactHeader N m sizes) 2:=by
    rw [RawHeader.wireFrom,h1];rfl
  rw [e0,e1,List.append_assoc]

theorem compact_logs (N m:ℕ) (sizes:Fin h→ℕ) (qs:List Recount.Request):
    Nat.log 2 N+Nat.log 2 m+2≤compactSize N m sizes qs:=by
  unfold compactSize
  rw [compact_header_prefix]
  simp only [List.length_append,FieldParse.wire,List.length_cons,List.length_replicate,compactWord_length]
  omega

theorem shared_width_compact (N m:ℕ) (sizes:Fin h→ℕ) (qs:List Recount.Request):
    RawWidth.width h N m≤(2*h+3)*compactSize N m sizes qs+2:=by
  exact (RawWidth.width_bound h N m).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (compact_logs N m sizes qs)) _)

theorem rank_log_bound (h N:ℕ):Nat.log 2 (h*N)+1≤h+Nat.log 2 N+1:=by
  have hN:N<2^(Nat.log 2 N+1):=Nat.lt_pow_succ_log_self (b:=2) (by decide) _
  have hh:h≤2^h:=Nat.lt_two_pow_self.le
  have hlt:h*N<2^h*2^(Nat.log 2 N+1):=by
    by_cases hp:h=0
    · subst h;simp
    · exact (Nat.mul_lt_mul_of_pos_left hN (by omega)).trans_le (Nat.mul_le_mul_right _ hh)
  rw [←pow_add] at hlt
  have ht:=Nat.log_lt_of_lt_pow' (b:=2) (by omega) hlt
  omega

/-- Any explicit polynomial extra width budget may be combined with the
literal guard/weight/rank width. The resulting encoding remains bounded
by an explicit polynomial in compact size for fixed h. -/
def chooseWidth (P:ℕ→ℕ) (N m:ℕ) (sizes:Fin h→ℕ) (qs:List Recount.Request):ℕ:=
  max (RawWidth.width h N m) (max (Nat.log 2 (h*N)+1) (P (compactSize N m sizes qs)))

theorem chooseWidth_bound (P:ℕ→ℕ) (N m:ℕ) (sizes:Fin h→ℕ) (qs:List Recount.Request):
    chooseWidth P N m sizes qs≤P (compactSize N m sizes qs)+(2*h+4)*compactSize N m sizes qs+h+3:=by
  have hw:=shared_width_compact N m sizes qs
  have hlog:=compact_logs N m sizes qs
  have hr:=rank_log_bound h N
  unfold chooseWidth
  apply max_le
  · have h:=Nat.mul_le_mul_right (compactSize N m sizes qs) (show 2*h+3≤2*h+4 by omega)
    omega
  · apply max_le
    · have h:=Nat.mul_le_mul_right (compactSize N m sizes qs) (show 1≤2*h+4 by omega)
      omega
    · omega

theorem chooseWidth_fit (P:ℕ→ℕ) (N m:ℕ) (sizes:Fin h→ℕ) (qs:List Recount.Request) (hh:0<h):
    let w:=chooseWidth P N m sizes qs
    0<w ∧ N<2^w ∧ m<2^w ∧ m^(2*h)<2^w ∧ Nat.log 2 N<2^w ∧
      2*AuxiliaryWeightMachine.num h N<2^w ∧ AuxiliaryWeightMachine.den h m<2^w ∧ h*N<2^w:=by
  intro w
  obtain ⟨hw,hN,hm,hp,hl,ha,hb⟩:=RawWidth.width_fit h N m hh
  have hW:RawWidth.width h N m≤w:=le_max_left _ _
  have hR:Nat.log 2 (h*N)+1≤w:=(le_max_left _ _).trans (le_max_right _ _)
  have H:(2:ℕ)^(RawWidth.width h N m)≤2^w:=Nat.pow_le_pow_right (by decide) hW
  have R:(2:ℕ)^(Nat.log 2 (h*N)+1)≤2^w:=Nat.pow_le_pow_right (by decide) hR
  exact ⟨hw.trans_le hW,hN.trans_le H,hm.trans_le H,hp.trans_le H,hl.trans_le H,ha.trans_le H,hb.trans_le H,
    (Nat.lt_pow_succ_log_self (b:=2) (by decide) _).trans_le R⟩

theorem chooseWidth_padding (P:ℕ→ℕ) (N m:ℕ) (sizes:Fin h→ℕ) (qs:List Recount.Request):
    let S:=compactSize N m sizes qs
    RawSmallPrep.size (chooseWidth P N m sizes qs) N m sizes (SparseExpand.encodeBinary (chooseWidth P N m sizes qs) qs)≤
      (2*(P S+(2*h+4)*S+h+3)+3)*S:=by
  exact polynomial_padding (fun S=>P S+(2*h+4)*S+h+3) _ N m sizes qs (chooseWidth_bound P N m sizes qs)
end SharpSparseBases.Algorithm.Binary.RawPadding
