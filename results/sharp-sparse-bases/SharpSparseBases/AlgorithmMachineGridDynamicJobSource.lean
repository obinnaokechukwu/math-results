module
public import SharpSparseBases.AlgorithmMachineGridDynamicJob
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridDynamicJob
open Turing ConditionalTM2 GridJobs GridLocalPlan GridDynamicOwners
universe u
variable {d a n m:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type u} {X Y:Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]

def rowLastValues (q:Job X Y b a) (rx:X≃Fin n) (ry:Y≃Fin m):Fin (arity q*2)→ℕ:=
  fun j=>let z:Fin (arity q)×Fin 2:=finProdFinEquiv.symm j
    if z.2.val=0 then (rx (cells q z.1).1).val else (ry (cells q z.1).2.2).val

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] in
theorem constant_exact {S:GridSupports Z b} {q:Job X Y b a} (p:OccPlan S q sizes) (rx:X≃Fin n) (ry:Y≃Fin m):
    constants (fun j=>(fixedRank q p j).getD 0) (rowLastValues q rx ry)=occConstants p rx ry:=by
  funext j
  refine Fin.addCases (fun i=>?_) (fun i=>?_) j
  · simp only [constants,occConstants,Fin.addCases_left,fixedRank]
    cases p.fixed (finProdFinEquiv.symm i) <;> rfl
  · simp [constants,occConstants,rowLastValues]

theorem rad_middle (n m:ℕ) (sizes:Fin d→ℕ):
    (fun i:Fin d=>LocalGridLookup.rad d n m sizes i.castSucc.succ)=sizes:=by
  funext i
  change (n::(List.ofFn sizes++[m]))[i.val+1]'(by simp)=sizes i
  rw [List.getElem_cons_succ,List.getElem_append_left (by simp),List.getElem_ofFn]

omit [Fintype X] [Fintype Y] in
theorem encoded_dynamic_source_job
    (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (alphabet:∀i,Z i≃Fin (sizes i))
    (base:SupportAssignment S) (q:Job X Y b a) (h:FullOrSingleton S) (rx:X≃Fin n) (ry:Y≃Fin m)
    (hj:0<arity q) (U w:ℕ) (hU:0<U) (hsize:∀i,sizes i≤U) (hspos:∀i,0<sizes i)
    (hslots:∀i,b i≤U) (hn:n≤U) (hm:m≤U) (hw:U^(2*(a+1)*d)<2^w):
    let p:=sourceOccPlan S alphabet base q h
    let L':=arity q*d
    let J:=arity q
    let support:=GridSupportLookup.supportCodes S alphabet base
    let P:=Fintype.card (OccPair q)
    let rad:=LocalGridLookup.rad d n m sizes
    let data:=LocalDense.table (LocalGridMembership.predicate rx alphabet ry F) (List.ofFn rad)
    let cost:=GridSupportInitLoop.onePrice (occAxis q) sizes support (occIndex q) (source_idx q alphabet base)
    let cap:=LocalOdometer.capacity (LocalOdometer.initialState (occRadix p))
    ∃ t≤(List.ofFn cost).sum+2*L'+5+U^L'*GridOccurrenceLoop.stepBound L' P J (d+2) U+
      2*U^(2*(a+1)*d)*(2*w+3)+6,
      Ticks (TM2.step (machine hj (geometry q) (pairs q))) t
        (cfg (some (.init (GridSupportInitLoop.start (fun _=>false)))) none
          (combined (slots q) (fun _=>0) (fun _=>0) (rowLastValues q rx ry) rad data w support []))
        (cfg none none
          (owners (GridOccurrenceBinary.owners (LocalOdometer.iterate (LocalOdometer.initialState (occRadix p)) cap)
              (slots q) (occConstants p rx ry) rad data 0 0 w (num F S base q) (den S q))
            support [])):=by
  dsimp only
  let p:=sourceOccPlan S alphabet base q h
  let J:=arity q
  let L':=J*d
  let P:=Fintype.card (OccPair q)
  let support:=GridSupportLookup.supportCodes S alphabet base
  let rad:=LocalGridLookup.rad d n m sizes
  let data:=LocalDense.table (LocalGridMembership.predicate rx alphabet ry F) (List.ofFn rad)
  let f:Fin L'→Bool:=fun j=>(p.fixed (finProdFinEquiv.symm j)).isSome
  let fixed:Fin L'→ℕ:=fun j=>(fixedRank q p j).getD 0
  let high:Fin L'→ℕ:=fun j=>occRadix p j-1
  let rowLast:=rowLastValues q rx ry
  let a0:=GridOccurrenceBinary.owners (J:=J) (LocalOdometer.initialState (occRadix p)) (slots q) (occConstants p rx ry) rad data 0 0 w 0 0
  let cap:=LocalOdometer.capacity (LocalOdometer.initialState (occRadix p))
  let a1:=GridOccurrenceBinary.owners (J:=J) (LocalOdometer.iterate (LocalOdometer.initialState (occRadix p)) cap)
    (slots q) (occConstants p rx ry) rad data 0 0 w (num F S base q) (den S q)
  obtain ⟨t1,ht1,r',hinit⟩:=encoded_source_plan q alphabet base h hspos none
  have haxis:axis d J=occAxis q:=rfl
  have hslotsEq:slots q=occIndex q:=rfl
  have hrad:(fun i:Fin d=>rad i.castSucc.succ)=sizes:=rad_middle n m sizes
  have hinit':Ticks (TM2.step (GridSupportInitLoop.machine (axis d J))) t1
      (GridSupportInitLoop.cfg (some (GridSupportInitLoop.start (fun _=>false))) none
        (fun i=>rad i.castSucc.succ) support (slots q) (fun _=>0) (fun _=>0))
      (GridSupportInitLoop.withFlags none r' (fun i=>rad i.castSucc.succ) support (slots q) fixed high (List.ofFn f)):=by
    rw [haxis,hrad,hslotsEq]
    exact hinit
  have h₁:=init_lift hj (geometry q) (pairs q) (slots q) fixed high rowLast rad data w support (List.ofFn f) t1 none r' hinit'
  have hconst:constants fixed rowLast=occConstants p rx ry:=constant_exact p rx ry
  have hstate:stateOf high=LocalOdometer.initialState (occRadix p):=rfl
  have hcombine:combined (slots q) fixed high rowLast rad data w support (List.ofFn f)=owners a0 support (List.ofFn f):=by
    unfold combined
    rw [hconst,hstate]
  rw [hcombine] at h₁
  obtain ⟨r'',h₂⟩:=parse_lift hj (geometry q) (pairs q) a0 support f r'
  have h₃:TM2.step (machine hj (geometry q) (pairs q)) (cfg (some (.parse (.done f))) r'' (owners a0 support []))=
      some (cfg (some (.occ f (entry d J P))) none (owners a0 support [])):=rfl
  obtain ⟨t4,ht4,hocc⟩:=encoded_source_job_binary F S alphabet base q h rx ry hj U w hU hsize hslots hn hm hw
  have hroute:route d J f=occRoute p:=route_flags_exact p
  have hocc':Ticks (TM2.step (GridOccurrenceBinary.machine hj (by change 0<d+2;omega) (route d J f) (geometry q) (pairs q))) t4
      ⟨some (entry d J P),none,a0⟩ ⟨none,none,a1⟩:=by
    rw [hroute]
    exact hocc
  have h₄:=occ_lift hj (geometry q) (pairs q) f a0 a1 support t4 none hocc'
  have h₅:TM2.step (machine hj (geometry q) (pairs q)) (cfg (some .done) none (owners a1 support []))=
      some (cfg none none (owners a1 support [])):=rfl
  exact ⟨t1+L'+1+t4+1,by dsimp [J,L'];omega,ticks_join (ticks_join (ticks_join (ticks_join h₁ h₂) (ticks_one h₃)) h₄) (ticks_one h₅)⟩

end SharpSparseBases.Algorithm.Binary.GridDynamicJob
