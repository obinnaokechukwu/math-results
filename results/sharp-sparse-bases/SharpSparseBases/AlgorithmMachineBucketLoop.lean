module
public import SharpSparseBases.AlgorithmMachineBucketScan
public import SharpSparseBases.AlgorithmMachineCopyWord
public import SharpSparseBases.AlgorithmMachineBitmap
import Mathlib.Tactic
/-! Actual descending score bucket loop. Original stable row score queue
and eligible-row mask are copied physically for every threshold; shared
quota persists, threshold decreases by one token, and actual selection
mask is merged into alternating physical accumulators. The loop includes
zero and consumes no supplied threshold list. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.BucketLoop
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | scan (b:BucketScan.Bank) | scores | eligible | saved | rev | mask (b:Bool) | unionRev
deriving DecidableEq, Repr, Fintype
inductive Phase | copy (side field:Bool) (p:CopyWord.Phase)
  | scan (side:Bool) (p:BucketScan.Phase) | union (side:Bool) (p:Bitmap.Phase)
  | decrement (side:Bool) | done
deriving DecidableEq, Repr
instance:Inhabited Phase:=⟨.done⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def copySlot (field:Bool):CopyWord.Bank→Bank
  | .source=>if field then .eligible else .scores
  | .saved=>.saved | .reverseCopy=>.rev
  | .forwardCopy=>.scan (if field then .eligible else .stream)
def copyLayout (field:Bool):Layout CopyWord.Alphabet Alphabet:=
  ⟨⟨copySlot field,by intro a b h;cases field <;> cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def scanLayout:Layout BucketScan.Alphabet Alphabet:=
  ⟨⟨Bank.scan,fun _ _ h=>Bank.scan.inj h⟩,fun _=>Equiv.refl Bool⟩
def unionSlot (side:Bool):Bitmap.Bank→Bank
  | .left=>.mask side | .right=>.scan .dense | .rev=>.unionRev | .out=>.mask (!side)
def unionLayout (side:Bool):Layout Bitmap.Alphabet Alphabet:=
  ⟨⟨unionSlot side,by intro a b h;cases side <;> cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .copy side field p=>relocate (copyLayout field) (Phase.copy side field)
      (fun _=>if field then .scan side .next else .copy side true (.read false)) (CopyWord.machine p)
  | .scan side p=>relocate scanLayout (Phase.scan side) (fun _=>.union side (.first .union)) (BucketScan.machine p)
  | .union side p=>relocate (unionLayout side) (Phase.union side) (fun _=>.decrement (!side)) (Bitmap.machine p)
  | .decrement side=>.pop (.scan .threshold) (fun _ b=>b) (.goto fun | some _=>.copy side false (.read false) | none=>.done)
  | .done=>.halt
def owners (scores eligible sc el dense:List Bool) (quota threshold:ℕ) (side:Bool) (mask:List Bool):Bank→List Bool
  | .scan b=>BucketScan.owners sc el dense quota threshold [] [] [] b
  | .scores=>scores | .eligible=>eligible
  | .mask b=>if b=side then mask else [] | _=>[]
def cfg (p:Option Phase) (v:Register) (scores eligible sc el dense:List Bool) (quota threshold:ℕ)
    (side:Bool) (mask:List Bool):Cfg:=⟨p,v,owners scores eligible sc el dense quota threshold side mask⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | copy s f p=>rw [machine,relocate_calls];exact CopyWord.stack_calls p
  | scan s p=>rw [machine,relocate_calls];exact BucketScan.stack_calls p
  | union s p=>rw [machine,relocate_calls];exact (Bitmap.stack_calls p).trans (by decide)
  | decrement s=>cases s <;> decide
  | done=>decide
theorem liftExact {K P:Type} [DecidableEq K]
    (e:Layout (fun _:K=>Bool) Alphabet) (tag:P→Phase) (finish:Register→Phase)
    (child:P→TM2.Stmt (fun _:K=>Bool) P Register)
    (code:∀p,machine (tag p)=relocate e tag finish (child p))
    {n} {start:TM2.Cfg (fun _:K=>Bool) P Register} {v:Register} {s:K→List Bool}
    (h:Ticks (TM2.step child) n start ⟨none,v,s⟩)
    {a b:Bank→List Bool} {q:P}
    (ha:Related e tag finish start ⟨some (tag q),start.var,a⟩)
    (hb:project e b=s) (hf:∀j,(∀k,j≠e.slot k)→b j=a j) :
    Ticks (TM2.step machine) n ⟨some (tag q),start.var,a⟩ ⟨some (finish v),v,b⟩ := by
  obtain ⟨t,ht,he,hframe⟩:=halt_to_next e tag finish child machine code h ha
  have H:t=b:=by
    funext j
    by_cases hj:∃k,j=e.slot k
    · obtain ⟨k,rfl⟩:=hj
      have e1:=congrFun he k
      have e2:=congrFun hb k
      have hmap:(t (e.slot k)).map (e.symbols k).symm=(b (e.slot k)).map (e.symbols k).symm:=e1.trans e2.symm
      have H:=congrArg (List.map (e.symbols k)) hmap
      simpa [List.map_map,Function.comp_def] using H
    · have hw:∀k,j≠e.slot k:=fun k hk=>hj ⟨k,hk⟩
      exact (hframe j hw).trans (hf j hw).symm
  rw [H] at ht
  exact ht


theorem copyScores (scores eligible mask:List Bool) (quota threshold:ℕ) (side:Bool) (v:Register):
    Ticks (TM2.step machine) (3*scores.length+4)
      (cfg (some (.copy side false (.read false))) v scores eligible [] [] [] quota threshold side mask)
      (cfg (some (.copy side true (.read false))) none scores eligible scores [] [] quota threshold side mask):=by
  apply liftExact (copyLayout false) (Phase.copy side false) (fun _=>.copy side true (.read false))
    CopyWord.machine (fun _=>rfl) (CopyWord.encoded_forward_copy scores v)
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj;cases j with
    | scan b=>cases b <;> first | rfl | exact (hj .forwardCopy rfl).elim
    | _=>rfl

theorem copyEligible (scores eligible mask:List Bool) (quota threshold:ℕ) (side:Bool):
    Ticks (TM2.step machine) (3*eligible.length+4)
      (cfg (some (.copy side true (.read false))) none scores eligible scores [] [] quota threshold side mask)
      (cfg (some (.scan side .next)) none scores eligible scores eligible [] quota threshold side mask):=by
  apply liftExact (copyLayout true) (Phase.copy side true) (fun _=>.scan side .next)
    CopyWord.machine (fun _=>rfl) (CopyWord.encoded_forward_copy eligible none)
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj;cases j with
    | scan b=>cases b <;> first | rfl | exact (hj .forwardCopy rfl).elim
    | _=>rfl

def scoreWire (scores:List ℕ):List Bool:=TrialList.queueWire (scores.map BucketScan.tok)
theorem bucketRun (scores:List ℕ) (eligible mask:List Bool) (quota threshold B:ℕ) (side:Bool)
    (hlen:scores.length=eligible.length) (hB:∀score∈scores,score≤B):
    let z:=BucketScan.scan threshold scores eligible quota []
    ∃n≤scores.length*BucketScan.stageClock threshold B+2,Ticks (TM2.step machine) n
      (cfg (some (.scan side .next)) none (scoreWire scores) eligible (scoreWire scores) eligible [] quota threshold side mask)
      (cfg (some (.union side (.first .union))) (some false) (scoreWire scores) eligible [] [] z.2 z.1 threshold side mask):=by
  intro z
  obtain ⟨n,hn,h⟩:=BucketScan.encoded_bucket threshold B scores eligible quota hlen hB
  refine ⟨n,hn,?_⟩
  apply liftExact scanLayout (Phase.scan side) (fun _=>.union side (.first .union)) BucketScan.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _ = _;rw [List.map_id];rfl
  · funext k;change List.map id _ = _;rw [List.map_id];rfl
  · intro j hj;cases j with
    | scan b=>exact (hj b rfl).elim
    | _=>rfl

theorem unionRun (scores eligible mask bits:List Bool) (quota threshold:ℕ) (side:Bool) (hlen:mask.length=bits.length):
    Ticks (TM2.step machine) (3*mask.length+3)
      (cfg (some (.union side (.first .union))) (some false) scores eligible [] [] bits quota threshold side mask)
      (cfg (some (.decrement (!side))) none scores eligible [] [] [] quota threshold (!side) (List.zipWith (·||·) mask bits)):=by
  apply liftExact (unionLayout side) (Phase.union side) (fun _=>.decrement (!side)) Bitmap.machine (fun _=>rfl)
    (Bitmap.encoded_mask .union mask bits hlen (some false))
  · refine ⟨rfl,rfl,?_⟩;funext k;cases side <;> cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases side <;> cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj;cases j with
    | scan b=>cases b <;> first | rfl | exact (hj .right rfl).elim
    | mask b=>cases side <;> cases b <;> first | exact (hj .left rfl).elim | exact (hj .out rfl).elim
    | _=>rfl


def passClock (scores:List ℕ) (B:ℕ) (threshold:ℕ):ℕ:=
  3*(scoreWire scores).length+4+3*scores.length+4+scores.length*BucketScan.stageClock threshold B+2+3*scores.length+3+1

set_option linter.unusedSimpArgs false in
theorem decrementStep (scores eligible mask:List Bool) (quota threshold:ℕ) (side:Bool):
    TM2.step machine (cfg (some (.decrement side)) none scores eligible [] [] [] quota (threshold+1) side mask)=
      some (cfg (some (.copy side false (.read false))) (some true) scores eligible [] [] [] quota threshold side mask):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,BucketScan.owners,BucketScan.tok,List.replicate_succ,Function.update]
  funext k;cases k with
  | scan b=>cases b <;> rfl
  | _=>rfl

set_option linter.unusedSimpArgs false in
theorem decrementEnd (scores eligible mask:List Bool) (quota:ℕ) (side:Bool):
    TM2.step machine (cfg (some (.decrement side)) none scores eligible [] [] [] quota 0 side mask)=
      some (cfg (some .done) none scores eligible [] [] [] quota 0 side mask):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,BucketScan.owners,BucketScan.tok,Function.update]

def pass (threshold:ℕ) (scores:List ℕ) (eligible:List Bool) (quota:ℕ) (mask:List Bool):ℕ×List Bool:=
  let z:=BucketScan.scan threshold scores eligible quota []
  (z.1,List.zipWith (·||·) mask z.2)

theorem pass_length (threshold:ℕ) (scores:List ℕ) (eligible mask:List Bool) (quota:ℕ)
    (hlen:scores.length=eligible.length) (hm:mask.length=scores.length):
    (pass threshold scores eligible quota mask).2.length=scores.length:=by
  simp [pass,List.length_zipWith,BucketScan.scan_length threshold scores eligible [] quota hlen,hm]

theorem onePass (threshold B:ℕ) (scores:List ℕ) (eligible mask:List Bool) (quota:ℕ) (side:Bool) (v:Register)
    (hlen:scores.length=eligible.length) (hm:mask.length=scores.length) (hB:∀score∈scores,score≤B):
    ∃n≤passClock scores B threshold,Ticks (TM2.step machine) n
      (cfg (some (.copy side false (.read false))) v (scoreWire scores) eligible [] [] [] quota threshold side mask)
      (cfg (some (if threshold=0 then .done else .copy (!side) false (.read false)))
        (if threshold=0 then none else some true) (scoreWire scores) eligible [] [] []
        (pass threshold scores eligible quota mask).1 (threshold-1) (!side) (pass threshold scores eligible quota mask).2):=by
  have h1:=copyScores (scoreWire scores) eligible mask quota threshold side v
  have h2:=copyEligible (scoreWire scores) eligible mask quota threshold side
  obtain ⟨t,ht,h3⟩:=bucketRun scores eligible mask quota threshold B side hlen hB
  let z:=BucketScan.scan threshold scores eligible quota []
  have hl:mask.length=z.2.length:=by simp [hm,z,BucketScan.scan_length threshold scores eligible [] quota hlen]
  have h4:=unionRun (scoreWire scores) eligible mask z.2 z.1 threshold side hl
  have ht' : t≤scores.length*BucketScan.stageClock threshold B+2:=ht
  cases threshold with
  | zero=>
    have h5:=ticks_one (decrementEnd (scoreWire scores) eligible (List.zipWith (·||·) mask z.2) z.1 (!side))
    refine ⟨3*(scoreWire scores).length+4+(3*eligible.length+4)+t+(3*mask.length+3)+1,?_,?_⟩
    · unfold passClock
      rw [←hlen,hm]
      omega
    · simpa [pass,z] using ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5
  | succ threshold=>
    have h5:=ticks_one (decrementStep (scoreWire scores) eligible (List.zipWith (·||·) mask z.2) z.1 threshold (!side))
    refine ⟨3*(scoreWire scores).length+4+(3*eligible.length+4)+t+(3*mask.length+3)+1,?_,?_⟩
    · unfold passClock
      rw [←hlen,hm]
      omega
    · simpa [pass,z] using ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5

def descend (scores:List ℕ) (eligible:List Bool):ℕ→ℕ→List Bool→ℕ×List Bool
  | 0,q,mask=>pass 0 scores eligible q mask
  | t+1,q,mask=>let z:=pass (t+1) scores eligible q mask;descend scores eligible t z.1 z.2

theorem passClock_mono (scores:List ℕ) (B a b:ℕ) (hab:a≤b):
    passClock scores B a≤passClock scores B b:=by
  have H:BucketScan.stageClock a B≤BucketScan.stageClock b B:=by unfold BucketScan.stageClock LevelMatch.clock;omega
  have H':=Nat.mul_le_mul_left scores.length H
  unfold passClock;omega

theorem loopRun (scores:List ℕ) (eligible mask:List Bool) (quota threshold B Q:ℕ) (hQ:threshold≤Q)
    (side:Bool) (v:Register) (hlen:scores.length=eligible.length) (hm:mask.length=scores.length) (hB:∀score∈scores,score≤B):
    ∃n≤(threshold+1)*passClock scores B Q,∃outSide:Bool,Ticks (TM2.step machine) n
      (cfg (some (.copy side false (.read false))) v (scoreWire scores) eligible [] [] [] quota threshold side mask)
      (cfg (some .done) none (scoreWire scores) eligible [] [] []
        (descend scores eligible threshold quota mask).1 0 outSide (descend scores eligible threshold quota mask).2):=by
  induction threshold generalizing quota mask side v with
  | zero=>
    obtain ⟨n,hn,h⟩:=onePass 0 B scores eligible mask quota side v hlen hm hB
    refine ⟨n,?_,!side,?_⟩
    · simpa using hn.trans (passClock_mono scores B 0 Q (by omega))
    · simpa [descend] using h
  | succ threshold ih=>
    obtain ⟨n,hn,h1⟩:=onePass (threshold+1) B scores eligible mask quota side v hlen hm hB
    let z:=pass (threshold+1) scores eligible quota mask
    have hz:z.2.length=scores.length:=pass_length _ _ _ _ _ hlen hm
    obtain ⟨t,ht,outSide,h2⟩:=ih z.2 z.1 (by omega) (!side) (some true) hz
    have hn':=hn.trans (passClock_mono scores B (threshold+1) Q hQ)
    refine ⟨n+t,?_,outSide,?_⟩
    · rw [Nat.add_mul,one_mul];omega
    · simpa [descend,z] using ticks_join h1 h2

theorem encoded_loop (scores:List ℕ) (eligible mask:List Bool) (quota threshold B:ℕ)
    (hlen:scores.length=eligible.length) (hm:mask.length=scores.length) (hB:∀score∈scores,score≤B):
    ∃n≤(threshold+1)*passClock scores B threshold+1,∃outSide:Bool,Ticks (TM2.step machine) n
      (cfg (some (.copy false false (.read false))) none (scoreWire scores) eligible [] [] [] quota threshold false mask)
      (cfg none none (scoreWire scores) eligible [] [] []
        (descend scores eligible threshold quota mask).1 0 outSide (descend scores eligible threshold quota mask).2):=by
  obtain ⟨n,hn,outSide,h1⟩:=loopRun scores eligible mask quota threshold B threshold (by omega) false none hlen hm hB
  have h2:TM2.step machine (cfg (some .done) none (scoreWire scores) eligible [] [] []
      (descend scores eligible threshold quota mask).1 0 outSide (descend scores eligible threshold quota mask).2)=
    some (cfg none none (scoreWire scores) eligible [] [] []
      (descend scores eligible threshold quota mask).1 0 outSide (descend scores eligible threshold quota mask).2):=rfl
  exact ⟨n+1,by omega,outSide,ticks_join h1 (ticks_one h2)⟩

end SharpSparseBases.Algorithm.Binary.BucketLoop
