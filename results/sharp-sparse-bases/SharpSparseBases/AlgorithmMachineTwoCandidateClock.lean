module
public import SharpSparseBases.AlgorithmMachineTwoBothClock
public import SharpSparseBases.AlgorithmMachineTwoAllCandidates

/-! Actual candidate generator and iteration clocks. Common score
word copies and source job execution are charged; the compiler
does not assume prepared candidate values. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoCandidateClock
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoTableCandidate TwoScoreSource TwoBothClock
variable {N R r p:ℕ} {Z:Fin 0→Type}

def generatorClock (R r W V J:ℕ):ℕ:=4*V+6+bothClock R r (W+5*(4*V+6)) J+1

theorem generator_bounded (X:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ)
    (pre:Fin p→Fin N) (hR:0<R) (hr:0<r) (hN:0<N) (hNX:N≤X) (hB:B≤X)
    (hf:∀ j,occurrenceCount pre j+l≤B) (hk:k≤B+1)
    (W:ℕ) (hW:max R r+1≤W)
    (hIn:Bounded (input T k B l pre hR hr).stk W):
    ∃ t≤generatorClock R r W (scaleWidth N B R r) (J X B (scaleWidth N B R r) l T pre),
      Ticks (TM2.step machine) t (input T k B l pre hR hr) (output T k B l pre hR hr):=by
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
  let W2:=W+5*(4*V+6)
  have hcopy:=ticks_join h1 h2
  have hcopyB:Bounded (owners g f p) W2:=by
    have h:=run_bound machine hcopy W 5 hIn stack_calls
    intro j
    have hh:=h j
    change (owners g f p j).length≤W+(2*f.length+3+(2*p.length+3))*5 at hh
    simp only [f,p,bits_length] at hh
    exact hh.trans (by unfold W2;omega)
  have hI:Bounded (TwoTableLoopSource.initialJob T pre [false]) W2:=by
    intro j
    exact hcopyB (.gen (true,.job j))
  have hTmp:∀ side j,((TwoTableLoopSource.template side B V l k (if side then D else U) T pre hR hr) j).length≤W2:=by
    intro side j
    cases side
    · exact hcopyB (.gen (false,.template j))
    · exact hcopyB (.gen (true,.template j))
  have hfit:=TwoTableLoopSource.candidate_fit T k B l pre hR hr hf
  obtain ⟨t,ht,h⟩:=both_bounded true false true X B V l k U D T pre hR hr hN hNX hB hf hk
    (scaleWidth_le N B R r) hfit.1 hfit.2.1 W2 (hW.trans (by unfold W2;omega)) hI hTmp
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
  refine ⟨_,?_,ticks_join (ticks_join (ticks_join h1 h2) hu) (ticks_one rfl)⟩
  change 2*f.length+3+(2*p.length+3)+t+1≤4*V+6+bothClock R r W2 (J X B V l T pre)+1
  have hfL:f.length=V:=bits_length _ _
  have hpL:p.length=V:=bits_length _ _
  omega
end SharpSparseBases.Algorithm.Binary.TwoCandidateClock
