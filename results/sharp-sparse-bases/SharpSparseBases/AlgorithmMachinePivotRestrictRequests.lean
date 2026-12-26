module
public import SharpSparseBases.AlgorithmMachineRecountSource
public import SharpSparseBases.AlgorithmSampleTrials
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotRestrictRequests
open Turing Turing.TM2to1 ConditionalTM2
open CountedStackCompiler

inductive Bank | input | mask | rev | out
deriving DecidableEq, Repr, Fintype
inductive Phase | next | flag | request (keep:Bool) | cell (keep:Bool) | address (keep:Bool) | drain | done
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def go (p:Phase):Stmt:=.goto fun _=>p
def write (b:Bool) (p:Phase):Stmt:=.push .rev (fun _=>b) (go p)
def copy (keep:Bool) (b:Bool) (p:Phase):Stmt:=if keep then write b p else go p
def machine:Phase→Stmt
 | .next=>.pop .input (fun _ b=>b) (.branch (· = some true) (write true .flag) (write false .drain))
 | .flag=>.pop .mask (fun _ b=>b) (.goto fun b=>.request (b.getD false))
 | .request k=>.pop .input (fun _ b=>b) (.branch (· = some true) (copy k true (.cell k)) (write false .next))
 | .cell k=>.pop .input (fun _ b=>b) (.branch (· = some true) (copy k true (.address k)) (copy k false (.request k)))
 | .address k=>.pop .input (fun _ b=>b) (.branch (· = some true) (copy k true (.cell k)) (copy k false (.address k)))
 | .drain=>.pop .rev (fun _ b=>b) (.branch Option.isSome (.push .out (fun b=>b.getD false) (go .drain)) (go .done))
 | .done=>.halt
def cfg (p:Option Phase) (v:Register) (src mask rev out:List Bool):Cfg:=⟨p,v,fun
 | .input=>src | .mask=>mask | .rev=>rev | .out=>out⟩
def kept (k:Bool) (xs:List Bool):List Bool:=if k then xs else []
theorem stack_calls (p:Phase):stackCalls (machine p)≤2:=by
 cases p with
 | request k | cell k | address k=>cases k <;> decide
 | _=>decide
set_option linter.unusedSimpArgs false in
theorem nextStep (src flags rev out:List Bool) (v:Register):
 TM2.step machine (cfg (some .next) v (true::src) flags rev out)=some (cfg (some .flag) (some true) src flags (true::rev) out):=by
 simp [TM2.step,TM2.stepAux,machine,cfg,write,go,Function.update];funext j;cases j <;> rfl
set_option linter.unusedSimpArgs false in
theorem flagStep (k:Bool) (src flags rev out:List Bool):
 TM2.step machine (cfg (some .flag) (some true) src (k::flags) rev out)=some (cfg (some (.request k)) (some k) src flags rev out):=by
 simp [TM2.step,TM2.stepAux,machine,cfg,Function.update];funext j;cases j <;> rfl
set_option linter.unusedSimpArgs false in
theorem addrStep (k b:Bool) (src flags rev out:List Bool) (v:Register):
 TM2.step machine (cfg (some (.address k)) v (b::src) flags rev out)=
 some (cfg (some (if b then .cell k else .address k)) (some b) src flags (kept k [b]++rev) out):=by
 cases k <;> cases b <;> simp [TM2.step,TM2.stepAux,machine,cfg,copy,write,go,kept,Function.update] <;> (funext j;cases j <;> rfl)
set_option linter.unusedSimpArgs false in
theorem cellStep (k b:Bool) (src flags rev out:List Bool) (v:Register):
 TM2.step machine (cfg (some (.cell k)) v (b::src) flags rev out)=
 some (cfg (some (if b then .address k else .request k)) (some b) src flags (kept k [b]++rev) out):=by
 cases k <;> cases b <;> simp [TM2.step,TM2.stepAux,machine,cfg,copy,write,go,kept,Function.update] <;> (funext j;cases j <;> rfl)
set_option linter.unusedSimpArgs false in
theorem requestStep (k b:Bool) (src flags rev out:List Bool) (v:Register):
 TM2.step machine (cfg (some (.request k)) v (b::src) flags rev out)=
 some (cfg (some (if b then .cell k else .next)) (some b) src flags (if b then kept k [true]++rev else false::rev) out):=by
 cases k <;> cases b <;> simp [TM2.step,TM2.stepAux,machine,cfg,copy,write,go,kept,Function.update] <;> (funext j;cases j <;> rfl)
theorem addrRun (k:Bool) (n:ℕ) (tail flags rev out:List Bool) (v:Register):
 Ticks (TM2.step machine) (n+1)
  (cfg (some (.address k)) v (List.replicate n false++true::tail) flags rev out)
  (cfg (some (.cell k)) (some true) tail flags ((kept k (List.replicate n false++[true])).reverse++rev) out):=by
 induction n generalizing rev v with
 | zero=>
   have h:=ticks_one (addrStep k true tail flags rev out v)
   cases k <;> simpa [kept] using h
 | succ n ih=>
   have h:=ticks_one (addrStep k false (List.replicate n false++true::tail) flags rev out v)
   have hh:=ticks_join h (ih (kept k [false]++rev) (some false))
   cases k <;> simpa [kept,List.replicate_succ,List.reverse_append,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh


theorem cellRun (k:Bool) (c:Recount.Cell) (tail flags rev out:List Bool) (v:Register):
 Ticks (TM2.step machine) (Recount.cellWire c).length
  (cfg (some (.cell k)) v (Recount.cellWire c++tail) flags rev out)
  (cfg (some (.request k)) (some false) tail flags ((kept k (Recount.cellWire c)).reverse++rev) out):=by
 induction c generalizing rev v with
 | nil=>
   have h:=ticks_one (cellStep k false tail flags rev out v)
   cases k <;> simpa [Recount.cellWire,kept] using h
 | cons n c ih=>
   have h:=ticks_one (cellStep k true (List.replicate n false++true::(Recount.cellWire c++tail)) flags rev out v)
   have h2:=addrRun k n (Recount.cellWire c++tail) flags (kept k [true]++rev) out (some true)
   have hh:=ticks_join (ticks_join h h2) (ih ((kept k (List.replicate n false++[true])).reverse++(kept k [true]++rev)) (some true))
   have he:1+(n+1)+(Recount.cellWire c).length=(Recount.cellWire (n::c)).length:=by simp [Recount.cellWire,Recount.addrWire];omega
   rw [he] at hh
   cases k <;> simpa [Recount.cellWire,Recount.addrWire,kept,List.reverse_append,List.append_assoc] using hh
theorem requestRun (k:Bool) (c:Recount.Request) (tail flags rev out:List Bool) (v:Register):
 Ticks (TM2.step machine) (Recount.requestWire c).length
  (cfg (some (.request k)) v (Recount.requestWire c++tail) flags rev out)
  (cfg (some .next) (some false) tail flags ((Recount.requestWire (if k then c else [])).reverse++rev) out):=by
 induction c generalizing rev v with
 | nil=>
   have h:=ticks_one (requestStep k false tail flags rev out v)
   cases k <;> simpa [Recount.requestWire,kept] using h
 | cons c cs ih=>
   have h:=ticks_one (requestStep k true (Recount.cellWire c++(Recount.requestWire cs++tail)) flags rev out v)
   have h2:=cellRun k c (Recount.requestWire cs++tail) flags (kept k [true]++rev) out (some true)
   have hh:=ticks_join (ticks_join h h2) (ih ((kept k (Recount.cellWire c)).reverse++(kept k [true]++rev)) (some false))
   cases k <;> simpa [Recount.requestWire,kept,List.reverse_append,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
def restrict (rs:List Recount.Request) (mask:List Bool):List Recount.Request:=
 List.zipWith (fun r b=>if b then r else []) rs mask
def payload (rs:List Recount.Request):List Bool:=rs.flatMap (fun r=>true::Recount.requestWire r)
theorem requestsRun (rs:List Recount.Request) (mask tail rev out:List Bool) (h:rs.length=mask.length) (v:Register):
 Ticks (TM2.step machine) ((payload rs).length+rs.length)
  (cfg (some .next) v (Recount.recountWire rs++tail) mask rev out)
  (cfg (some .next) (if rs.isEmpty then v else some false) (false::tail) [] ((payload (restrict rs mask)).reverse++rev) out):=by
 induction rs generalizing mask rev v with
 | nil=>cases mask with
   | nil=>simp [Recount.recountWire,restrict,payload];exact .nil _
   | cons b bs=>simp at h
 | cons r rs ih=>
   cases mask with
   | nil=>simp at h
   | cons k ks=>
     have hh:rs.length=ks.length:=by simpa using h
     have h1:=ticks_one (nextStep (Recount.requestWire r++(Recount.recountWire rs++tail)) (k::ks) rev out v)
     have h2:=ticks_one (flagStep k (Recount.requestWire r++(Recount.recountWire rs++tail)) ks (true::rev) out)
     have h3:=requestRun k r (Recount.recountWire rs++tail) ks (true::rev) out (some k)
     have H:=ticks_join (ticks_join (ticks_join h1 h2) h3)
         (ih ks ((Recount.requestWire (if k then r else [])).reverse++true::rev) hh (some false))

     have he:1+1+(Recount.requestWire r).length+((payload rs).length+rs.length)=
       (payload (r::rs)).length+(r::rs).length:=by simp [payload];omega
     rw [he] at H
     cases k <;> simpa [Recount.recountWire,restrict,payload,List.reverse_append,List.append_assoc] using H


set_option linter.unusedSimpArgs false in
theorem endStep (rev:List Bool) (v:Register):
 TM2.step machine (cfg (some .next) v [false] [] rev [])=some (cfg (some .drain) (some false) [] [] (false::rev) []):=by
 simp [TM2.step,TM2.stepAux,machine,cfg,write,go,Function.update];funext j;cases j <;> rfl
set_option linter.unusedSimpArgs false in
theorem drainRun (rev out:List Bool) (v:Register):
 ∃w,Ticks (TM2.step machine) rev.length (cfg (some .drain) v [] [] rev out)
   (cfg (some .drain) w [] [] [] (rev.reverse++out)):=by
 induction rev generalizing out v with
 | nil=>exact ⟨v,.nil _⟩
 | cons b bs ih=>
   have h:TM2.step machine (cfg (some .drain) v [] [] (b::bs) out)=some (cfg (some .drain) (some b) [] [] bs (b::out)):=by
     simp [TM2.step,TM2.stepAux,machine,cfg,go,Function.update];funext j;cases j <;> rfl
   obtain ⟨w,hw⟩:=ih (b::out) (some b)
   exact ⟨w,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons h hw⟩
theorem payload_bound (rs:List Recount.Request) (mask:List Bool) (h:rs.length=mask.length):
 (payload (restrict rs mask)).length≤(payload rs).length:=by
 induction rs generalizing mask with
 | nil=>simp [restrict,payload]
 | cons a rs ih=>
   cases mask with
   | nil=>simp [restrict,payload]
   | cons b bs=>
     have hh:rs.length=bs.length:=by simpa using h
     have H:=ih bs hh
     cases b <;> simp [restrict,payload] at H ⊢
     · simp [Recount.requestWire] at *
       omega
     · omega
set_option linter.unusedSimpArgs false in
theorem encoded (rs:List Recount.Request) (mask:List Bool) (h:rs.length=mask.length):
 ∃t≤2*(Recount.recountWire rs).length+rs.length+3,
  Ticks (TM2.step machine) t (cfg (some .next) none (Recount.recountWire rs) mask [] [])
    (cfg none none [] [] [] (Recount.recountWire (restrict rs mask))):=by
 have h1:=requestsRun rs mask [] [] [] h none
 let r:=restrict rs mask
 have h2:=ticks_one (endStep (payload r).reverse (if rs.isEmpty then none else some false))
 have h1':Ticks (TM2.step machine) ((payload rs).length+rs.length)
  (cfg (some .next) none (Recount.recountWire rs) mask [] [])
  (cfg (some .next) (if rs.isEmpty then none else some false) [false] [] (payload r).reverse []) := by simpa [r] using h1
 obtain ⟨v,h3⟩:=drainRun (false::(payload r).reverse) [] (some false)
 have h3':Ticks (TM2.step machine) (payload r).length.succ (cfg (some .drain) (some false) [] [] (false::(payload r).reverse) [])
  (cfg (some .drain) v [] [] [] (Recount.recountWire r)):=by simpa [payload,Recount.recountWire,List.reverse_cons] using h3
 have h4:TM2.step machine (cfg (some .drain) v [] [] [] (Recount.recountWire r))=some (cfg (some .done) none [] [] [] (Recount.recountWire r)):=by simp [TM2.step,TM2.stepAux,machine,cfg,go,Function.update]
 have h5:TM2.step machine (cfg (some .done) none [] [] [] (Recount.recountWire r))=some (cfg none none [] [] [] (Recount.recountWire r)):=rfl
 refine ⟨_,?_,ticks_join (ticks_join (ticks_join (ticks_join h1' h2) h3') (ticks_one h4)) (ticks_one h5)⟩
 have hb: (payload r).length≤(payload rs).length:=payload_bound rs mask h
 change (payload rs).length+rs.length+1+(payload r).length.succ+1+1≤2*(Recount.recountWire rs).length+rs.length+3
 have he:(Recount.recountWire rs).length=(payload rs).length+1:=by simp [Recount.recountWire,payload]
 omega



open SharpSparseBases.Algorithm
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)]
def restrictIncidence (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z)) (remaining:Finset (Fin C)):
 Fin C→List (GridCell (Fin R) (Fin N) Z):=fun c=>if c∈remaining then incidence c else []
theorem restrict_source (order:List (Recount.Label R N Z)) 
 (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z)) (remaining:Finset (Fin C)):
 restrict (Recount.sourceRequests order incidence) (Bitmap.mask remaining)=
 Recount.sourceRequests order (restrictIncidence incidence remaining):=by
 apply List.ext_getElem
 · simp [restrict,Recount.sourceRequests,Bitmap.mask]
 · intro i hi hj
   have h:i<C:=by simpa [Recount.sourceRequests] using hj
   simp only [restrict,List.getElem_zipWith,Recount.sourceRequests,Bitmap.mask,List.getElem_ofFn,restrictIncidence]
   by_cases hm:(⟨i,h⟩:Fin C) ∈ remaining <;> simp [hm]
omit [∀i,DecidableEq (Z i)] in
theorem restrict_incidence_correct
 (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
 (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z)) (remaining:Finset (Fin C))
 (hinc:∀c x,x∈incidence c↔x∈E c) :
 ∀c x,x∈restrictIncidence incidence remaining c↔x∈restrictRemaining E remaining c:=by
 intro c x;by_cases h:c∈remaining <;> simp [restrictIncidence,restrictRemaining,h,hinc]
theorem encoded_source (order:List (Recount.Label R N Z))
 (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z)) (remaining:Finset (Fin C)):
 let src:=Recount.sourceRequests order incidence
 ∃t≤2*(Recount.recountWire src).length+C+3,
  Ticks (TM2.step machine) t (cfg (some .next) none (Recount.recountWire src) (Bitmap.mask remaining) [] [])
   (cfg none none [] [] [] (Recount.recountWire (Recount.sourceRequests order (restrictIncidence incidence remaining)))):=by
 intro src
 obtain ⟨t,ht,h⟩:=encoded src (Bitmap.mask remaining) (by simp [src,Recount.sourceRequests,Bitmap.mask])
 rw [restrict_source order incidence remaining] at h
 exact ⟨t,by simpa [src,Recount.sourceRequests] using ht,h⟩
end SharpSparseBases.Algorithm.Binary.PivotRestrictRequests
