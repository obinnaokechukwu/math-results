module
public import SharpSparseBases.AlgorithmMachineSparseExpand
public import SharpSparseBases.AlgorithmMachineRecountSource
import Mathlib.Tactic

/-! Uniform clock from raw sparse bit length and the small-size rank guard.
No output-sized charge is concealed in the large-size branch. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SparseExpand
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

def rate (K:ℕ):ℕ:=4*K+12
theorem bitField_length (w:List Bool):(CoeffLoad.bitField w).length=2*w.length+1:=by
  induction w with
  | nil=>rfl
  | cons b w ih=>simp [CoeffLoad.bitField,ih,Nat.mul_succ]

theorem addrClock_bound (w:List Bool) (K:ℕ) (h:value w≤K):
    addrClock w≤(1+(CoeffLoad.bitField w).length)*rate K := by
  have hm:=Nat.mul_le_mul_left w.length (show 3*value w+4≤3*K+4 by omega)
  unfold addrClock rate
  rw [bitField_length]
  nlinarith

theorem cellClock_bound (c:Cell) (K:ℕ) (h:∀w∈c,value w≤K):
    cellClock c≤(SparseRepresentatives.cellWire c).length*rate K:=by
  induction c with
  | nil=>simp [cellClock,SparseRepresentatives.cellWire,rate]
  | cons w ws ih=>
    have h1:=addrClock_bound w K (h w (by simp))
    have h2:=ih (fun x hx=>h x (by simp [hx]))
    change addrClock w+cellClock ws≤_
    have he:(SparseRepresentatives.cellWire (w::ws)).length=1+(CoeffLoad.bitField w).length+(SparseRepresentatives.cellWire ws).length:=by
      simp [SparseRepresentatives.cellWire,List.length_flatMap];omega
    rw [he,Nat.add_mul];omega

theorem requestClock_bound (cs:Request) (K:ℕ) (h:∀c∈cs,∀w∈c,value w≤K):
    requestClock cs≤(SparseRepresentatives.requestWire cs).length*rate K:=by
  induction cs with
  | nil=>simp [requestClock,SparseRepresentatives.requestWire,rate]
  | cons c cs ih=>
    have h1:=cellClock_bound c K (h c (by simp))
    have h2:=ih (fun c hc=>h c (by simp [hc]))
    change 1+cellClock c+requestClock cs≤_
    have he:(SparseRepresentatives.requestWire (c::cs)).length=1+(SparseRepresentatives.cellWire c).length+(SparseRepresentatives.requestWire cs).length:=by
      simp [SparseRepresentatives.requestWire,List.length_flatMap];omega
    rw [he,Nat.add_mul,Nat.add_mul,one_mul]
    have hp:1≤rate K:=by unfold rate;omega
    omega

theorem allClock_bound (rs:List Request) (K:ℕ) (h:∀r∈rs,∀c∈r,∀w∈c,value w≤K):
    allClock rs≤(SparseRepresentatives.inputWire rs).length*rate K:=by
  induction rs with
  | nil=>simp [allClock,SparseRepresentatives.inputWire,rate]
  | cons r rs ih=>
    have h1:=requestClock_bound r K (h r (by simp))
    have h2:=ih (fun x hx=>h x (by simp [hx]))
    change 1+requestClock r+allClock rs≤_
    have he:(SparseRepresentatives.inputWire (r::rs)).length=1+(SparseRepresentatives.requestWire r).length+(SparseRepresentatives.inputWire rs).length:=by
      simp [SparseRepresentatives.inputWire,List.length_flatMap];omega
    rw [he,Nat.add_mul,Nat.add_mul,one_mul]
    have hp:1≤rate K:=by unfold rate;omega
    omega

theorem cellSize_bound (cs:Cell) (K:ℕ) (h:∀c∈cs,value c≤K):
    (Recount.cellWire (decodeCell cs)).length≤(SparseRepresentatives.cellWire cs).length*(K+2):=by
  induction cs with
  | nil=>simp [decodeCell,Recount.cellWire,SparseRepresentatives.cellWire]
  | cons c cs ih=>
    have hh:=h c (by simp)
    have hi:=ih (fun w hw=>h w (by simp [hw]))
    have he:(Recount.cellWire (decodeCell (c::cs))).length=(value c+2)+(Recount.cellWire (decodeCell cs)).length:=by
      simp [Recount.cellWire,decodeCell,Recount.addrWire,List.length_flatMap];omega
    have hf:(SparseRepresentatives.cellWire (c::cs)).length=(1+(CoeffLoad.bitField c).length)+(SparseRepresentatives.cellWire cs).length:=by
      simp [SparseRepresentatives.cellWire,List.length_flatMap];omega
    rw [he,hf,Nat.add_mul,Nat.add_mul,one_mul]
    omega

theorem requestSize_bound (cs:Request) (K:ℕ) (h:∀c∈cs,∀w∈c,value w≤K):
    (Recount.requestWire (cs.map decodeCell)).length≤(SparseRepresentatives.requestWire cs).length*(K+2):=by
  induction cs with
  | nil=>simp [Recount.requestWire,SparseRepresentatives.requestWire]
  | cons c cs ih=>
    have hh:=cellSize_bound c K (h c (by simp))
    have hi:=ih (fun w hw=>h w (by simp [hw]))
    have he:(Recount.requestWire ((c::cs).map decodeCell)).length=1+(Recount.cellWire (decodeCell c)).length+(Recount.requestWire (cs.map decodeCell)).length:=by
      simp [Recount.requestWire,List.length_flatMap];omega
    have hf:(SparseRepresentatives.requestWire (c::cs)).length=1+(SparseRepresentatives.cellWire c).length+(SparseRepresentatives.requestWire cs).length:=by
      simp [SparseRepresentatives.requestWire,List.length_flatMap];omega
    rw [he,hf,Nat.add_mul,Nat.add_mul,one_mul];omega

theorem outputSize_bound (rs:List Request) (K:ℕ) (h:∀r∈rs,∀c∈r,∀w∈c,value w≤K):
    (Recount.recountWire (decodeRequests rs)).length≤(SparseRepresentatives.inputWire rs).length*(K+2):=by
  induction rs with
  | nil=>simp [decodeRequests,Recount.recountWire,SparseRepresentatives.inputWire]
  | cons r rs ih=>
    have hh:=requestSize_bound r K (h r (by simp))
    have hi:=ih (fun w hw=>h w (by simp [hw]))
    have he:(Recount.recountWire (decodeRequests (r::rs))).length=1+(Recount.requestWire (r.map decodeCell)).length+(Recount.recountWire (decodeRequests rs)).length:=by
      simp [Recount.recountWire,decodeRequests,List.length_flatMap];omega
    have hf:(SparseRepresentatives.inputWire (r::rs)).length=1+(SparseRepresentatives.requestWire r).length+(SparseRepresentatives.inputWire rs).length:=by
      simp [SparseRepresentatives.inputWire,List.length_flatMap];omega
    rw [he,hf,Nat.add_mul,Nat.add_mul,one_mul];omega

def polynomial (S K:ℕ):ℕ:=S*(5*K+14)+2
theorem clock_bound (rs:List Request) (K:ℕ) (h:∀r∈rs,∀c∈r,∀w∈c,value w≤K):
    clock rs≤polynomial (SparseRepresentatives.inputWire rs).length K:=by
  have h1:=allClock_bound rs K h
  have h2:=outputSize_bound rs K h
  unfold clock polynomial rate at *
  nlinarith

theorem input_bound (rs:List Request):Bounded (input rs).stk (SparseRepresentatives.inputWire rs).length:=by
  intro k
  cases k with
  | convert k=>cases k <;> simp [input,clean,cfg,owners,BinaryUnaryCount.owners]
  | _=>simp [input,clean,cfg,owners]

private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial

theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

def ordinaryClock (S K:ℕ):ℕ:=let n:=polynomial S K;n*(1+3*(2*(S+3*n)+3))
theorem encoded_expand_one_tape (rs:List Request) (K:ℕ) (h:∀r∈rs,∀c∈r,∀w∈c,value w≤K):
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤ordinaryClock (SparseRepresentatives.inputWire rs).length K,
      TrCfg (output rs) z ∧ Ticks (TM1.step (tr machine)) t (packedTape (SparseRepresentatives.inputWire rs).length (input rs)) z:=by
  obtain ⟨n,hn,hT⟩:=encoded_expand rs
  have hb:=input_bound rs
  obtain ⟨z,t,ht,hr,hs⟩:=translate_run machine hT (packedTape_related _ _ hb) _ 3 hb stack_calls
  have hN:=hn.trans (clock_bound rs K h)
  exact ⟨z,t,ht.trans (by unfold ordinaryClock;exact Nat.mul_le_mul hN (by omega)),hr,hs⟩

def encodeBinary (w:ℕ) (rs:List Recount.Request):List Request:=rs.map fun r=>r.map fun c=>c.map (bits w)

theorem decodeBinaryCell (w:ℕ) (c:Recount.Cell) (h:∀i∈c,i<2^w) :
    (c.map (bits w)).map value=c:=by
  induction c with
  | nil=>rfl
  | cons i c ih=>
    simp only [List.map_cons]
    rw [value_bits (h i (by simp)),ih (fun j hj=>h j (by simp [hj]))]

theorem decodeBinaryRequest (w:ℕ) (r:Recount.Request) (h:∀c∈r,∀i∈c,i<2^w) :
    (r.map fun c=>c.map (bits w)).map decodeCell=r:=by
  induction r with
  | nil=>rfl
  | cons c r ih=>
    simp only [List.map_cons,decodeCell]
    rw [decodeBinaryCell w c (h c (by simp))]
    have hh:=ih (fun c hc=>h c (by simp [hc]))
    exact congrArg (List.cons c) hh

theorem decodeBinary (w:ℕ) (rs:List Recount.Request) (h:∀r∈rs,∀c∈r,∀i∈c,i<2^w):
    decodeRequests (encodeBinary w rs)=rs := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    change ((r.map fun c=>c.map (bits w)).map decodeCell)::decodeRequests (encodeBinary w rs)=r::rs
    rw [decodeBinaryRequest w r (h r (by simp)),ih (fun r hr=>h r (by simp [hr]))]

theorem encoded_small_source (w h m N:ℕ) (hsmall:N≤m^(2*h)) (rs:List Recount.Request)
    (hfit:∀r∈rs,∀c∈r,∀i∈c,i<2^w) (hrank:∀r∈rs,∀c∈r,∀i∈c,i≤h*N):
    let raw:=encodeBinary w rs
    ∃ z:TapeCfg Alphabet Phase Register,
      ∃ t≤ordinaryClock (SparseRepresentatives.inputWire raw).length (h*m^(2*h)),
      TrCfg (clean none none [] [] (Recount.recountWire rs)) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (SparseRepresentatives.inputWire raw).length (input raw)) z:=by
  intro raw
  have hbound:∀r∈raw,∀c∈r,∀b∈c,value b≤h*m^(2*h):=by
    intro r hr c hc b hb
    obtain ⟨r',hr',rfl⟩:=List.mem_map.mp hr
    obtain ⟨c',hc',rfl⟩:=List.mem_map.mp hc
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hb
    rw [value_bits (hfit r' hr' c' hc' i hi)]
    exact (hrank r' hr' c' hc' i hi).trans (Nat.mul_le_mul_left h hsmall)
  obtain ⟨z,t,ht,hrel,hRun⟩:=encoded_expand_one_tape raw (h*m^(2*h)) hbound
  change TrCfg (clean none none [] [] (Recount.recountWire (decodeRequests raw))) z at hrel
  rw [decodeBinary w rs hfit] at hrel
  exact ⟨z,t,ht,hrel,hRun⟩

end SharpSparseBases.Algorithm.Binary.SparseExpand
