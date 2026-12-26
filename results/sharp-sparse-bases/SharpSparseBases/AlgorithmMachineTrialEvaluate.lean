module
public import SharpSparseBases.AlgorithmMachineCandidateBuild
public import SharpSparseBases.AlgorithmMachineMaskIntersection
public import SharpSparseBases.AlgorithmMachineRecount
public import SharpSparseBases.AlgorithmMachineCopyWord
import Mathlib.Tactic

/-! Physical evaluation of a generated candidate box on the current
residual. Retained incidence/weight/denominator/residual/zero words
are copied by actual paid copy machines. The real box mask is used by
nested recount, then ordinary intersection with the current residual,
then the actual candidate cost/count/ratio/serialization controller.
Every table is retained and all dynamic scratch is emptied at the end. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TrialEvaluate
open Turing Turing.TM2to1 StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

inductive Field | incidence | weights | D | residual | zeroNum | zeroCount
deriving DecidableEq, Repr, Fintype
inductive Bank | static (f:Field) | build (b:CandidateBuild.Bank) | recount (b:Recount.Bank)
  | inter (b:MaskIntersection.Bank) | copySaved | copyRev
deriving DecidableEq, Repr, Fintype
inductive Phase | copy (f:Field) (p:CopyWord.Phase) | recount (p:Recount.Phase)
  | inter (p:MaskIntersection.Phase) | build (p:CandidateBuild.Phase) | done
deriving DecidableEq, Repr
instance : Inhabited Phase:=⟨.copy .incidence (.read false)⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
abbrev Cfg:=TM2.Cfg Alphabet Phase Register

def copyTarget:Field→Bank
  | .incidence=>.recount .stream
  | .weights=>.build (.weight .stream)
  | .D=>.build .D
  | .residual=>.inter .right
  | .zeroNum=>.build .num
  | .zeroCount=>.build .countVal
def copySlot (f:Field):CopyWord.Bank→Bank
  | .source=>.static f | .saved=>.copySaved | .reverseCopy=>.copyRev | .forwardCopy=>copyTarget f
def copyLayout (f:Field):Layout CopyWord.Alphabet Alphabet:=
  ⟨⟨copySlot f,by intro a b h;cases f <;> cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩

def recSlot:Recount.Bank→Bank
  | .read .data=>.build .box
  | b=>.recount b
def recLayout:Layout Recount.Alphabet Alphabet:=
  ⟨⟨recSlot,by
    intro a b h
    cases a <;> cases b <;> first | rfl | cases h | (rename_i k l;cases k <;> cases l <;> first | rfl | cases h) | (rename_i k; cases k <;> cases h)⟩,fun _=>Equiv.refl Bool⟩
def interSlot:MaskIntersection.Bank→Bank
  | .left=>.recount .marks
  | .out=>.build .marks
  | b=>.inter b
def interLayout:Layout MaskIntersection.Alphabet Alphabet:=
  ⟨⟨interSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def buildLayout:Layout CandidateBuild.Alphabet Alphabet:=
  ⟨⟨Bank.build,fun _ _ h=>Bank.build.inj h⟩,fun _=>Equiv.refl Bool⟩
def copyNext (f:Field) (_:Register):Phase:=
  match f with
  | .incidence=>.copy .weights (.read false)
  | .weights=>.copy .D (.read false)
  | .D=>.copy .residual (.read false)
  | .residual=>.copy .zeroNum (.read false)
  | .zeroNum=>.copy .zeroCount (.read false)
  | .zeroCount=>.recount .request
def machine:Phase→Stmt
  | .copy f p=>relocate (copyLayout f) (Phase.copy f) (copyNext f) (CopyWord.machine p)
  | .recount p=>relocate recLayout Phase.recount (fun _=>.inter (.first .inter)) (Recount.machine p)
  | .inter p=>relocate interLayout Phase.inter (fun _=>.build (.weight .next)) (MaskIntersection.machine p)
  | .build p=>relocate buildLayout Phase.build (fun _=>.done) (CandidateBuild.machine p)
  | .done=>.halt

theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | copy f p=>rw [machine,relocate_calls];exact (CopyWord.stack_calls p).trans (by decide)
  | recount p=>rw [machine,relocate_calls];exact Recount.stack_calls p
  | inter p=>rw [machine,relocate_calls];exact (MaskIntersection.stack_calls p).trans (by decide)
  | build p=>rw [machine,relocate_calls];exact (CandidateBuild.stack_calls p).trans (by decide)
  | done=>decide

def state (p:Option Phase) (r:Register) (s:Bank→List Bool):Cfg:=⟨p,r,s⟩

def initialOwners (box tail:List Bool) (static:Field→List Bool):Bank→List Bool
  | .static f=>static f | .build .box=>box | .build .out=>tail | _=>[]

def staticWords (w D:ℕ) (weights:List ℕ) (requests:List Recount.Request) (residual:List Bool):Field→List Bool
  | .incidence=>Recount.recountWire requests
  | .weights=>WeightScan.rawWeights w weights
  | .D=>(bits w D).reverse
  | .residual=>residual
  | .zeroNum|.zeroCount=>bits w 0

def copied (f:Field) (s:Bank→List Bool):Bank→List Bool:=Function.update s (copyTarget f) (s (.static f))

def prepareOwners (box tail:List Bool) (static:Field→List Bool):Bank→List Bool:=
  copied .zeroCount (copied .zeroNum (copied .residual (copied .D (copied .weights (copied .incidence (initialOwners box tail static))))))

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

set_option linter.unusedSimpArgs false in
theorem copyRun (f:Field) (s:Bank→List Bool)
    (h1:s .copySaved=[]) (h2:s .copyRev=[]) (h3:s (copyTarget f)=[]) :
    Ticks (TM2.step machine) (3*(s (.static f)).length+4)
      (state (some (.copy f (.read false))) none s)
      (state (some (copyNext f none)) none (copied f s)) := by
  have h:=CopyWord.encoded_forward_copy (s (.static f)) none
  apply liftExact (copyLayout f) (Phase.copy f) (copyNext f) CopyWord.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩
    funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id]
    all_goals first | rfl | exact h1 | exact h2 | exact h3
  · funext k
    cases f <;> cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> simp [copied,copyLayout,copySlot,copyTarget,CopyWord.owners,h1,h2,Function.update_of_ne]
  · intro j hj
    have he:j≠copyTarget f:=hj .forwardCopy
    exact Function.update_of_ne he ..

def copyClock (static:Field→List Bool):ℕ:=
  3*(static .incidence).length+4+(3*(static .weights).length+4)+(3*(static .D).length+4)+
  (3*(static .residual).length+4)+(3*(static .zeroNum).length+4)+(3*(static .zeroCount).length+4)

theorem prepareRun (box tail:List Bool) (static:Field→List Bool) :
    Ticks (TM2.step machine) (copyClock static)
      (state (some (.copy .incidence (.read false))) none (initialOwners box tail static))
      (state (some (.recount .request)) none (prepareOwners box tail static)) := by
  let s0:=initialOwners box tail static
  let s1:=copied .incidence s0
  let s2:=copied .weights s1
  let s3:=copied .D s2
  let s4:=copied .residual s3
  let s5:=copied .zeroNum s4
  have h1:=copyRun .incidence s0 rfl rfl rfl
  have h2:=copyRun .weights s1 rfl rfl rfl
  have h3:=copyRun .D s2 rfl rfl rfl
  have h4:=copyRun .residual s3 rfl rfl rfl
  have h5:=copyRun .zeroNum s4 rfl rfl rfl
  have h6:=copyRun .zeroCount s5 rfl rfl rfl
  exact ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) h6

def recOwners (box tail cover:List Bool) (static:Field→List Bool):Bank→List Bool:=
  Function.update (Function.update (prepareOwners box tail static) (.recount .stream) []) (.recount .marks) cover

def buildOwners (box tail served:List Bool) (static:Field→List Bool):Bank→List Bool:=
  Function.update (Function.update (recOwners box tail [] static) (.inter .right) []) (.build .marks) served

theorem recountRun (w D:ℕ) (box tail residual:List Bool) (weights:List ℕ) (requests:List Recount.Request)
    (h:∀q∈requests,∀c∈q,∀i∈c,i<box.length) :
    let static:=staticWords w D weights requests residual
    Ticks (TM2.step machine) (Recount.clock requests)
      (state (some (.recount .request)) none (prepareOwners box tail static))
      (state (some (.inter (.first .inter))) none (recOwners box tail (requests.map (Recount.requestHit box)) static)) := by
  intro static
  have h:=Recount.encoded_recount box requests h
  apply liftExact recLayout Phase.recount (fun _=>.inter (.first .inter)) Recount.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩
    funext k
    cases k with
    | read b=>cases b <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
    | _=>change List.map id _ = _;rw [List.map_id];rfl
  · funext k
    cases k with
    | read b=>cases b <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
    | _=>change List.map id _ = _;rw [List.map_id];rfl
  · intro j hj
    cases j with
    | recount b=>cases b <;> first | rfl | exact (hj .stream rfl).elim | exact (hj .marks rfl).elim
    | _=>rfl

theorem intersectRun (w D:ℕ) (box tail residual cover:List Bool) (weights:List ℕ) (requests:List Recount.Request)
    (h:cover.length=residual.length) :
    let static:=staticWords w D weights requests residual
    Ticks (TM2.step machine) (3*cover.length+3)
      (state (some (.inter (.first .inter))) none (recOwners box tail cover static))
      (state (some (.build (.weight .next))) none
        (buildOwners box tail (List.zipWith (MaskIntersection.bitOp .inter) cover residual) static)) := by
  intro static
  have h:=MaskIntersection.encoded_mask .inter cover residual h none
  apply liftExact interLayout Phase.inter (fun _=>.build (.weight .next)) MaskIntersection.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj
    cases j with
    | build b=>cases b <;> first | rfl | exact (hj .out rfl).elim
    | recount b=>cases b <;> first | rfl | exact (hj .left rfl).elim
    | inter b=>cases b <;> first | rfl | exact (hj .right rfl).elim
    | _=>rfl


theorem buildRun (w D:ℕ) (box tail residual served:List Bool) (weights:List ℕ) (requests:List Recount.Request)
    (he:box.length=weights.length) (hn:WeightScan.dot box weights<2^w)
    (hm:served.length<2^w) (hd:D<2^w) (hp:D*MaskCount.ones served<2^w) :
    let static:=staticWords w D weights requests residual
    ∃n≤CandidateBuild.totalClock w box.length served.length,Ticks (TM2.step machine) n
      (state (some (.build (.weight .next))) none (buildOwners box tail served static))
      (state (some .done) none (initialOwners [] (CandidateBuild.emitted w D box served tail weights) static)) := by
  intro static
  have h:∃n≤CandidateBuild.totalClock w box.length served.length,Ticks (TM2.step CandidateBuild.machine) n
      (CandidateBuild.cfg (some (.weight .next)) none box served (bits w 0) (bits w 0) [] [] (bits w D).reverse (WeightScan.rawWeights w weights) tail)
      (CandidateBuild.cfg none none [] [] [] [] [] [] [] [] (CandidateBuild.emitted w D box served tail weights)) := by
    by_cases hpos:0<MaskCount.ones served
    · obtain ⟨n,hn,ht⟩:=CandidateBuild.encoded_positive w D box served tail weights he hn hm hd hp hpos
      exact ⟨n,hn.trans (Nat.le_add_right ..),by simpa [CandidateBuild.emitted,hpos] using ht⟩
    · obtain ⟨n,hn,ht⟩:=CandidateBuild.encoded_zero w D box served tail weights he hn hm (by omega)
      exact ⟨n,hn.trans (Nat.le_add_left ..),by simpa [CandidateBuild.emitted,hpos] using ht⟩
  obtain ⟨n,hn,h⟩:=h
  refine ⟨n,hn,?_⟩
  apply liftExact buildLayout Phase.build (fun _=>.done) CandidateBuild.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩
    funext k
    cases k with
    | weight b=>cases b <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
    | count b=>cases b <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
    | mul b=>cases b <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
    | emit b=>cases b <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
    | _=>change List.map id _ = _;rw [List.map_id];rfl
  · funext k
    cases k with
    | weight b=>cases b <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
    | _=>change List.map id _ = _;rw [List.map_id];rfl
  · intro j hj
    cases j with
    | build b=>exact (hj b rfl).elim
    | recount b=>cases b with
      | read b=>cases b <;> rfl
      | _=>rfl
    | inter b=>cases b <;> rfl
    | _=>rfl

def servedMask (box residual:List Bool) (requests:List Recount.Request):List Bool:=
  List.zipWith (MaskIntersection.bitOp .inter) (requests.map (Recount.requestHit box)) residual

def clock (w D K:ℕ) (weights:List ℕ) (requests:List Recount.Request) (residual:List Bool):ℕ:=
  copyClock (staticWords w D weights requests residual)+Recount.clock requests+3*requests.length+3+
    CandidateBuild.totalClock w K requests.length+1

theorem encoded_evaluate (w D:ℕ) (box tail residual:List Bool) (weights:List ℕ) (requests:List Recount.Request)
    (haddr:∀q∈requests,∀c∈q,∀i∈c,i<box.length)
    (he:box.length=weights.length) (hres:requests.length=residual.length)
    (hn:WeightScan.dot box weights<2^w) (hm:residual.length<2^w) (hd:D<2^w)
    (hp:D*MaskCount.ones (servedMask box residual requests)<2^w) :
    let static:=staticWords w D weights requests residual
    ∃n≤clock w D box.length weights requests residual,Ticks (TM2.step machine) n
      (state (some (.copy .incidence (.read false))) none (initialOwners box tail static))
      (state none none (initialOwners [] (CandidateBuild.emitted w D box (servedMask box residual requests) tail weights) static)) := by
  intro static
  have h1:=prepareRun box tail static
  have h2:=recountRun w D box tail residual weights requests haddr
  have hc:(requests.map (Recount.requestHit box)).length=residual.length:=by simpa using hres
  have h3:=intersectRun w D box tail residual (requests.map (Recount.requestHit box)) weights requests hc
  have hlen:(servedMask box residual requests).length=requests.length:=by simp [servedMask,List.length_zipWith,←hres]
  obtain ⟨n,hn',h4⟩:=buildRun w D box tail residual (servedMask box residual requests) weights requests he hn
    (by rwa [hlen,hres]) hd hp
  let out:=CandidateBuild.emitted w D box (servedMask box residual requests) tail weights
  have h5:TM2.step machine (state (some .done) none (initialOwners [] out static))=some (state none none (initialOwners [] out static)):=rfl
  rw [List.length_map] at h3
  refine ⟨_,?_,ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) (ticks_one h5)⟩
  rw [hlen] at hn'
  unfold clock
  change _≤copyClock static+Recount.clock requests+3*requests.length+3+CandidateBuild.totalClock w box.length requests.length+1
  omega


def size (w K C I W T:ℕ):ℕ:=K+C+I+W+3*w+T

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
theorem input_bound (w D:ℕ) (box tail residual:List Bool) (weights:List ℕ) (requests:List Recount.Request) :
    Bounded (state (some (.copy .incidence (.read false))) none
      (initialOwners box tail (staticWords w D weights requests residual))).stk
      (size w box.length residual.length (Recount.recountWire requests).length (WeightScan.rawWeights w weights).length tail.length) := by
  intro k
  cases k with
  | static f=>cases f <;> simp [state,initialOwners,staticWords,size,bits_length,List.length_reverse] <;> omega
  | build b=>cases b <;> simp [state,initialOwners,size] <;> omega
  | _=>simp [state,initialOwners]

def limit (w K C I W:ℕ):ℕ:=
  3*(I+W+3*w+C)+24+(7*I+3)+3*C+3+CandidateBuild.totalClock w K C+1

theorem clock_le (w D K:ℕ) (weights:List ℕ) (requests:List Recount.Request) (residual:List Bool)
    (hres:requests.length=residual.length) :
    clock w D K weights requests residual≤limit w K residual.length
      (Recount.recountWire requests).length (WeightScan.rawWeights w weights).length := by
  have h:=Recount.clock_le requests
  unfold clock limit copyClock
  simp [staticWords,bits_length,List.length_reverse,hres] at *
  omega

def ordinaryClock (w K C I W T:ℕ):ℕ:=
  let n:=limit w K C I W
  n*(1+4*(2*(size w K C I W T+4*n)+3))

theorem encoded_evaluate_one_tape (w D:ℕ) (box tail residual:List Bool) (weights:List ℕ) (requests:List Recount.Request)
    (haddr:∀q∈requests,∀c∈q,∀i∈c,i<box.length)
    (he:box.length=weights.length) (hres:requests.length=residual.length)
    (hn:WeightScan.dot box weights<2^w) (hm:residual.length<2^w) (hd:D<2^w)
    (hp:D*MaskCount.ones (servedMask box residual requests)<2^w) :
    let static:=staticWords w D weights requests residual
    let I:=(Recount.recountWire requests).length
    let W:=(WeightScan.rawWeights w weights).length
    ∃ z:TapeCfg Alphabet Phase Register,∃t≤ordinaryClock w box.length residual.length I W tail.length,
      TrCfg (state none none (initialOwners [] (CandidateBuild.emitted w D box (servedMask box residual requests) tail weights) static)) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (size w box.length residual.length I W tail.length)
        (state (some (.copy .incidence (.read false))) none (initialOwners box tail static))) z := by
  intro static I W
  obtain ⟨n,hn,ht⟩:=encoded_evaluate w D box tail residual weights requests haddr he hres hn hm hd hp
  have hb:=input_bound w D box tail residual weights requests
  obtain ⟨z,t,hclock,hrel,hrun⟩:=translate_run machine ht (packedTape_related _ _ hb) _ 4 hb stack_calls
  have hN:=hn.trans (clock_le w D box.length weights requests residual hres)
  refine ⟨z,t,hclock.trans ?_,hrel,hrun⟩
  unfold ordinaryClock
  dsimp [I,W]
  exact Nat.mul_le_mul hN (by omega)

end SharpSparseBases.Algorithm.Binary.TrialEvaluate
