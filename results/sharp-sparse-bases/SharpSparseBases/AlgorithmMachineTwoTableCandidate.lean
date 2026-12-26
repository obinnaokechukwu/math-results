module
public import SharpSparseBases.AlgorithmMachineTwoTableBoth
public import SharpSparseBases.AlgorithmMachineCopyWord

/-! Actual candidate stream from the source table, current candidate
prefix, and the two retained initial physical scale words. Both numeric
template fields start empty and are filled by real reverse-copy steps.
No per-job weights, descriptors, factor packets or score list supplied. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoTableCandidate
set_option synthInstance.maxSize 10000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 0
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoTableLoopSource TwoCountJobs TwoScoreSource
inductive Bank | gen (j:TwoTableBoth.Bank) | weight (b:Bool) | saved | scratch deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | copy (b:Bool) (p:CopyWord.Phase) | generate (p:TwoTableBoth.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def numerator : TwoFrameRearm.Scratch :=
  ⟨.job (.inr (.writer (some 10))),by decide⟩
def numBank (b:Bool):TwoTableBoth.Bank:=(b,.template numerator)
def copySlot (b:Bool):CopyWord.Bank→Bank
  | .source=>.weight b | .saved=>.saved | .reverseCopy=>.gen (numBank b) | .forwardCopy=>.scratch
def copyLayout (b:Bool):Layout CopyWord.Alphabet Alphabet:=
  ⟨⟨copySlot b,by intro a c h;cases a <;> cases c <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def genLayout:Layout TwoTableBoth.Alphabet Alphabet:=⟨⟨Bank.gen,fun _ _ h=>Bank.gen.inj h⟩,fun _=>Equiv.refl Bool⟩
def next (b:Bool):Phase:=if b then .generate (.generate true TwoTableLoop.start) else .copy true (.read true)
noncomputable def machine:Phase→Stmt
  | .copy b p=>relocate (copyLayout b) (Phase.copy b) (fun _=>next b) (CopyWord.machine p)
  | .generate p=>relocate genLayout Phase.generate (fun _=>.done) (TwoTableBoth.machine true false true p)
  | .done=>.halt
def owners (g:TwoTableBoth.Bank→List Bool) (f p:List Bool):Bank→List Bool
  | .gen j=>g j | .weight false=>f | .weight true=>p | _=>[]
def blank (g:TwoTableBoth.Bank→List Bool):TwoTableBoth.Bank→List Bool:=
  Function.update (Function.update g (numBank false) []) (numBank true) []
variable {N R r p:ℕ} {Z:Fin 0→Type}
def input (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N) (hR:0<R) (hr:0<r):Cfg :=
  let v:=scaleWidth N B R r
  let u:=2*initialTwoKCount T k B
  let d:=initialTwoJCount T k B
  ⟨some (.copy false (.read true)),none,owners
    (blank (TwoTableBoth.input true B v l k u d T pre hR hr).stk)
    (bits v u) (bits v d)⟩
def output (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N) (hR:0<R) (hr:0<r):Cfg :=
  let v:=scaleWidth N B R r
  let u:=2*initialTwoKCount T k B
  let d:=initialTwoJCount T k B
  ⟨none,none,owners (TwoTableBoth.output true false true B v l k u d T pre hR hr).stk (bits v u) (bits v d)⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p with
  | copy b p=>rw [machine,relocate_calls];exact (CopyWord.stack_calls p).trans (by decide)
  | generate p=>rw [machine,relocate_calls];exact TwoTableBoth.stack_calls _ _ _ _
  | done=>decide

theorem copy_run (b:Bool) (g:TwoTableBoth.Bank→List Bool) (f p:List Bool) (h:g (numBank b)=[]):
    Ticks (TM2.step machine) (2*(if b then p else f).length+3)
      ⟨some (.copy b (.read true)),none,owners g f p⟩
      ⟨some (next b),none,owners (Function.update g (numBank b) (if b then p else f).reverse) f p⟩:=by
  let x:=if b then p else f
  have hR:Related (copyLayout b) (Phase.copy b) (fun _=>next b)
      (CopyWord.cfg (some (.read true)) none x [] [] []) ⟨some (.copy b (.read true)),none,owners g f p⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> cases b <;> simp [project,copyLayout,copySlot,owners,CopyWord.cfg,CopyWord.owners,x,h]
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next (copyLayout b) (Phase.copy b) (fun _=>next b)
    CopyWord.machine machine (fun _=>rfl) (CopyWord.encoded_reverse_copy x none) hR
  have hget(j:CopyWord.Bank):u (copySlot b j)=CopyWord.owners x [] x.reverse [] j:=by
    have h:=congrFun huv j;change (u (copySlot b j)).map id=_ at h;rw [List.map_id] at h;exact h
  have he:u=owners (Function.update g (numBank b) x.reverse) f p:=by
    funext q
    cases q with
    | gen q=>
      by_cases hq:q=numBank b
      · subst q;rw [owners,Function.update_self];exact hget .reverseCopy
      · rw [huf _ (by
          intro k;cases k with
          | source=>intro e;cases e
          | saved=>intro e;cases e
          | reverseCopy=>intro e;exact hq (Bank.gen.inj e)
          | forwardCopy=>intro e;cases e)]
        simp [owners,Function.update_of_ne hq]
    | weight q=>
      by_cases hq:q=b
      · subst q;cases b <;> exact hget .source
      · have h:=huf (.weight q) (by
          intro k;cases k with
          | source=>intro e;exact hq (Bank.weight.inj e)
          | saved=>intro e;cases e
          | reverseCopy=>intro e;cases e
          | forwardCopy=>intro e;cases e)
        rw [h];cases q <;> rfl
    | saved=>exact hget .saved
    | scratch=>exact hget .forwardCopy
  subst u;exact hu

theorem numerator_exact (b:Bool) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (B V l k U D:ℕ)
    (pre:Fin p→Fin N) (hR:0<R) (hr:0<r) (hv:width N B≤V):
    (TwoTableBoth.input true B V l k U D T pre hR hr).stk (numBank b)=
      (bits V (if b then D else U)).reverse:=by
  have hW:width N B+(V-width N B)=V:=by omega
  cases b
  · change (bits (width N B+(V-width N B)) U).reverse=_;rw [hW];rfl
  · change (bits (width N B+(V-width N B)) D).reverse=_;rw [hW];rfl

theorem actual_generator (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hf:∀ j,occurrenceCount pre j+l≤B):
    ∃ t,Ticks (TM2.step machine) t (input T k B l pre hR hr) (output T k B l pre hR hr):=by
  let V:=scaleWidth N B R r
  let U:=2*initialTwoKCount T k B
  let D:=initialTwoJCount T k B
  let g:=(TwoTableBoth.input true B V l k U D T pre hR hr).stk
  let gO:=(TwoTableBoth.output true false true B V l k U D T pre hR hr).stk
  let q:=blank g
  let f:=bits V U
  let p:=bits V D
  have h0:q (numBank false)=[]:=by simp [q,blank,numBank,Function.update]
  have h1:=copy_run false q f p h0
  let q1:=Function.update q (numBank false) f.reverse
  have h0':q1 (numBank true)=[]:=by simp [q1,q,blank,numBank,Function.update]
  have h2:=copy_run true q1 f p h0'
  have he:Function.update q1 (numBank true) p.reverse=g:=by
    funext j
    unfold q1 q blank
    by_cases h:j=numBank false
    · subst j;simp [Function.update,numBank]
      exact (numerator_exact false T B V l k U D pre hR hr (scaleWidth_le N B R r)).symm
    · by_cases h':j=numBank true
      · subst j;simp [Function.update,numBank]
        exact (numerator_exact true T B V l k U D pre hR hr (scaleWidth_le N B R r)).symm
      · simp [Function.update_of_ne,h,h']
  change Ticks (TM2.step machine) (2*p.length+3)
    ⟨some (.copy true (.read true)),none,owners q1 f p⟩
    ⟨some (next true),none,owners (Function.update q1 (numBank true) p.reverse) f p⟩ at h2
  rw [he] at h2
  obtain ⟨t,h⟩:=TwoTableBoth.actual_both true false true B V l k U D T pre hR hr hN hf
  have hR':Related genLayout Phase.generate (fun _=>.done)
      (TwoTableBoth.input true B V l k U D T pre hR hr)
      ⟨some (.generate (.generate true TwoTableLoop.start)),none,owners g f p⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext j;change (g j).map id=_;rw [List.map_id]
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next genLayout Phase.generate (fun _=>.done)
    (TwoTableBoth.machine true false true) machine (fun _=>rfl) h hR'
  have eu:u=owners gO f p:=by
    funext j;cases j with
    | gen j=>have h:=congrFun huv j;change (u (.gen j)).map id=_ at h;rw [List.map_id] at h;exact h
    | weight b=>cases b <;> exact huf _ (by intro k e;cases e)
    | saved=>exact huf _ (by intro k e;cases e)
    | scratch=>exact huf _ (by intro k e;cases e)
  subst u
  exact ⟨_,ticks_join (ticks_join (ticks_join h1 h2) hu) (ticks_one rfl)⟩

theorem actual_stream (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r):
    (output T k B l pre hR hr).stk (.gen (true,TwoTableBoth.outputBank))=
      (candidateGenerated T k B l pre hR hr).flatMap RawScoreLoop.Job.wire++[false]:=by
  exact TwoTableBoth.joined_stream false true B (scaleWidth N B R r) l k
    (2*initialTwoKCount T k B) (initialTwoJCount T k B) T pre hR hr
end SharpSparseBases.Algorithm.Binary.TwoTableCandidate
