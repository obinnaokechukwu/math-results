module
public import SharpSparseBases.AlgorithmMachineThinScan
import Mathlib.Tactic

/-! Polynomial physical clock in the literal original serialized incidence
length, not in a supplied intermediate retained tape. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ThinScan
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

def payloadLen (xs:Request):ℕ:=(xs.map fun a=>(Recount.cellWire a).length+1).sum

theorem requestWire_length (xs:Request):(Recount.requestWire xs).length=payloadLen xs+1 := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [Recount.requestWire,payloadLen,List.length_flatMap] at *;omega

theorem payload_cons (a:Cell) (xs:Request):payloadLen (a::xs)=(Recount.cellWire a).length+1+payloadLen xs := rfl

theorem count_le_payload (xs:Request):xs.length≤payloadLen xs:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>simp only [payload_cons,List.length_cons];omega

theorem cell_le_payload (a:Cell) (xs:Request) (ha:a∈xs):(Recount.cellWire a).length≤payloadLen xs := by
  induction xs with
  | nil=>simp at ha
  | cons b bs ih=>
    rw [payload_cons]
    rcases List.mem_cons.mp ha with rfl|ha
    · omega
    · exact (ih ha).trans (by omega)

theorem keep_payload (a:Cell) (kept:Request):payloadLen (keepNext a kept)≤(Recount.cellWire a).length+1+payloadLen kept:=by
  unfold keepNext;split <;> simp [payload_cons]

theorem rawThin_payload (xs kept:Request):payloadLen (rawThin xs kept)≤payloadLen xs+payloadLen kept := by
  induction xs generalizing kept with
  | nil=>simp [rawThin,payloadLen]
  | cons a as ih=>
    change payloadLen (rawThin as (keepNext a kept))≤_
    have h:=ih (keepNext a kept)
    have hh:=keep_payload a kept
    rw [payload_cons]
    omega

theorem garbageNext_bound (a:Cell) (kept:Request) (g:List Bool) :
    (garbageNext a kept g).length≤(Recount.cellWire a).length+g.length:=by
  unfold garbageNext;split <;> simp

theorem requestGarbage_bound (xs kept:Request) (g:List Bool):
    (requestGarbage xs kept g).length≤payloadLen xs+g.length:=by
  induction xs generalizing kept g with
  | nil=>simp [requestGarbage,payloadLen]
  | cons a as ih=>
    change (requestGarbage as (keepNext a kept) (garbageNext a kept g)).length≤_
    have h:=ih (keepNext a kept) (garbageNext a kept g)
    have hg:=garbageNext_bound a kept g
    rw [payload_cons];omega

theorem pairClock_le (a b:Cell) :
    ThinPair.compareClock a b≤(Recount.cellWire a).length+(Recount.cellWire b).length:=by
  induction a generalizing b with
  | nil=>cases b <;> simp [ThinPair.compareClock,Recount.cellWire,Recount.addrWire,List.length_flatMap]; omega
  | cons x xs ih=>
    cases b with
    | nil=>simp [ThinPair.compareClock,Recount.cellWire,Recount.addrWire,List.length_flatMap]
    | cons y ys=>
      have h:=ih ys
      simp [ThinPair.compareClock,Recount.cellWire,Recount.addrWire,List.length_flatMap] at *;omega

theorem scanClock_bound (a:Cell) (kept:Request) (W:ℕ)
    (ha:(Recount.cellWire a).length≤W) (hk:∀b∈kept,(Recount.cellWire b).length≤W):
    scanClock a kept≤kept.length*(3*W+4)+1 := by
  induction kept with
  | nil=>simp [scanClock]
  | cons b bs ih=>
    have hp:=pairClock_le a b
    have h:=ih (fun x hx=>hk x (by simp [hx]))
    have hb:=hk b (by simp)
    change ThinPair.compareClock a b+(Recount.cellWire a).length+4+scanClock a bs≤(bs.length+1)*(3*W+4)+1
    rw [Nat.add_mul,one_mul]
    omega

def candidateLimit (W:ℕ):ℕ:=W*(3*W+4)+6*W+10

theorem candidateClock_bound (a:Cell) (kept:Request) (W:ℕ)
    (ha:(Recount.cellWire a).length≤W) (hk:(Recount.requestWire kept).length≤W):
    candidateClock a kept≤candidateLimit W := by
  have hkp:payloadLen kept≤W:=by rw [requestWire_length] at hk;omega
  have hc:kept.length≤W:=(count_le_payload kept).trans hkp
  have hs:=scanClock_bound a kept W ha (fun b hb=>(cell_le_payload b kept hb).trans hkp)
  have hm:=Nat.mul_le_mul_right (3*W+4) hc
  unfold candidateClock candidateLimit
  omega

theorem requestClock_bound (xs kept:Request) (W:ℕ)
    (h:payloadLen xs+payloadLen kept+1≤W):
    requestClock xs kept≤(xs.length+1)*candidateLimit W := by
  induction xs generalizing kept with
  | nil=>
    have hh:(Recount.requestWire kept).length≤W:=by rw [requestWire_length];simpa [payloadLen] using h
    change 1+(Recount.requestWire kept).length+1≤1*candidateLimit W
    unfold candidateLimit;omega
  | cons a as ih=>
    have hc:=keep_payload a kept
    rw [payload_cons] at h
    have h' :payloadLen as+payloadLen (keepNext a kept)+1≤W:=by omega
    have hrun:=ih (keepNext a kept) h'
    have hb:=candidateClock_bound a kept W (by omega) (by rw [requestWire_length];omega)
    change candidateClock a kept+requestClock as (keepNext a kept)≤(as.length+1+1)*candidateLimit W
    rw [Nat.add_mul,one_mul];omega

def totalPayload (xs:List Request):ℕ:=(xs.map fun a=>payloadLen a+2).sum

theorem recountWire_length (xs:List Request):(Recount.recountWire xs).length=totalPayload xs+1 := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have h:=requestWire_length x
    simp [Recount.recountWire,totalPayload,List.length_flatMap] at *;omega

theorem total_cons (a:Request) (xs:List Request):totalPayload (a::xs)=payloadLen a+2+totalPayload xs:=rfl

theorem allGarbage_bound (xs:List Request) (g:List Bool):
    (allGarbage xs g).length≤totalPayload xs+g.length := by
  induction xs generalizing g with
  | nil=>simp [allGarbage,totalPayload]
  | cons a as ih=>
    change (allGarbage as (requestGarbage a [] g)).length≤_
    have h:=ih (requestGarbage a [] g)
    have hh:=requestGarbage_bound a [] g
    rw [total_cons];omega

theorem outputWire_length (xs:List Request):(outputWire xs).length≤(Recount.recountWire xs).length:=by
  unfold outputWire
  rw [recountWire_length,recountWire_length]
  induction xs with
  | nil=>rfl
  | cons a as ih=>
    rw [List.map_cons,total_cons,total_cons]
    have ha:=rawThin_payload a []
    simp only [show payloadLen []=0 by rfl,add_zero] at ha
    omega

theorem allClock_bound (xs:List Request) (W:ℕ) (h:totalPayload xs+1≤W):
    allClock xs≤xs.length*(1+(W+1)*candidateLimit W)+1:=by
  induction xs with
  | nil=>simp [allClock]
  | cons a as ih=>
    rw [total_cons] at h
    have hr:=requestClock_bound a [] W (by simpa [payloadLen] using (show payloadLen a+1≤W by omega))
    have hc:=count_le_payload a
    have hmul:=Nat.mul_le_mul_right (candidateLimit W) (show a.length+1≤W+1 by omega)
    have hrun:=ih (by omega)
    change 1+requestClock a []+allClock as≤(as.length+1)*(1+(W+1)*candidateLimit W)+1
    rw [Nat.add_mul,one_mul];omega

theorem total_count_le (xs:List Request):xs.length≤totalPayload xs:=by
  induction xs with
  | nil=>rfl
  | cons a as ih=>rw [total_cons,List.length_cons];omega

def polynomial (W:ℕ):ℕ:=W*(1+(W+1)*candidateLimit W)+2*W+4

theorem clock_polynomial (xs:List Request):clock xs≤polynomial (Recount.recountWire xs).length:=by
  let W:=(Recount.recountWire xs).length
  have hW:totalPayload xs+1=W:= (recountWire_length xs).symm
  have hc:=allClock_bound xs W hW.le
  have hmul:=Nat.mul_le_mul_right (1+(W+1)*candidateLimit W) (show xs.length≤W from (total_count_le xs).trans (by omega))
  have hg:=allGarbage_bound xs []
  have ho:=outputWire_length xs
  change clock xs≤polynomial W
  unfold clock polynomial
  change (outputWire xs).length≤W at ho
  simp only [List.length_nil,add_zero] at hg
  omega

theorem input_bound (xs:List Request):Bounded (input xs).stk (Recount.recountWire xs).length:=by
  intro k
  cases k with
  | pair k=>cases k <;> simp [input,clean,cfg,owners,ThinPair.owners]
  | _=>simp [input,clean,cfg,owners]

def ordinaryClock (W:ℕ):ℕ:=
  let n:=polynomial W
  n*(1+3*(2*(W+3*n)+3))

theorem encoded_thin_one_tape (h:ℕ) (xs:List Request) (hlen:∀a∈xs,∀b∈a,b.length=h) :
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤ordinaryClock (Recount.recountWire xs).length,
      TrCfg (clean none none [] [] [] (outputWire xs) []) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (Recount.recountWire xs).length (input xs)) z := by
  obtain ⟨n,hn,ht⟩:=encoded_thin h xs hlen
  have hb:=input_bound xs
  obtain ⟨z,t,hclock,hrel,hrun⟩:=translate_run machine ht (packedTape_related _ _ hb) _ 3 hb stack_calls
  have hN:=hn.trans (clock_polynomial xs)
  refine ⟨z,t,hclock.trans ?_,hrel,hrun⟩
  unfold ordinaryClock
  exact Nat.mul_le_mul hN (by omega)

end SharpSparseBases.Algorithm.Binary.ThinScan
