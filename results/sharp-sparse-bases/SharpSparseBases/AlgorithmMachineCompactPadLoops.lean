module
public import SharpSparseBases.AlgorithmMachineCompactPadSparse
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactPad
open Turing ConditionalTM2
open SparseRepresentatives (Cell Request cellWire requestWire inputWire)
variable {K:ℕ}

def padCell (w:ℕ) (c:Cell):Cell:=c.map (fill w)
def padRequest (w:ℕ) (r:Request):Request:=r.map (padCell w)
def padRequests (w:ℕ) (rs:List Request):List Request:=rs.map (padRequest w)
def fitCell (w:ℕ) (c:Cell):Prop:=∀xs∈c,xs.length≤w
def fitRequest (w:ℕ) (r:Request):Prop:=∀c∈r,fitCell w c
def fitRequests (w:ℕ) (rs:List Request):Prop:=∀r∈rs,fitRequest w r
def unitClock (w:ℕ):ℕ:=4*w+7

theorem cell_wire_cons (x:List Bool) (c:Cell):cellWire (x::c)=(true::CoeffLoad.bitField x)++cellWire c:=by
 simp [cellWire,List.flatMap_cons,List.append_assoc]
theorem request_wire_cons (c:Cell) (r:Request):requestWire (c::r)=(true::cellWire c)++requestWire r:=by
 simp [requestWire,List.flatMap_cons,List.append_assoc]
theorem input_wire_cons (r:Request) (rs:List Request):inputWire (r::rs)=(true::requestWire r)++inputWire rs:=by
 simp [inputWire,List.flatMap_cons,List.append_assoc]

theorem cellRun (w:ℕ) (c:Cell) (raw rev out:List Bool) (h:fitCell w c) (v:Register):
 ∃n≤unitClock w*(cellWire c).length,Ticks (TM2.step machine) n
 (clean (K:=K) (some .coord) v w (cellWire c++raw) rev out)
 (clean (some .cell) (some false) w raw ((cellWire (padCell w c)).reverse++rev) out):=by
 induction c generalizing rev v with
 | nil=>
   refine ⟨1,?_,?_⟩
   · simp [cellWire,unitClock]
   · exact ticks_one (markerStep .coord (.reset .sparse false) .cell rfl w false raw rev out v)
 | cons x c ih=>
   obtain ⟨n,hn,h1⟩:=coordRun (K:=K) w x (cellWire c++raw) rev out (h x (by simp)) v
   obtain ⟨m,hm,h2⟩:=ih ((true::CoeffLoad.bitField (fill w x)).reverse++rev) (fun z hz=>h z (by simp [hz])) none
   have e:cellWire (padCell w (x::c))=(true::CoeffLoad.bitField (fill w x))++cellWire (padCell w c):=by
     change cellWire (fill w x::padCell w c)=_;rw [cell_wire_cons]
   rw [cell_wire_cons,e,List.reverse_append,List.append_assoc]
   have H:=ticks_join h1 h2
   refine ⟨_,?_,by simpa [List.append_assoc] using H⟩
   simp only [List.length_append,List.length_cons,Nat.mul_add,unitClock] at *
   omega

theorem requestRun (w:ℕ) (r:Request) (raw rev out:List Bool) (h:fitRequest w r) (v:Register):
 ∃n≤unitClock w*(requestWire r).length,Ticks (TM2.step machine) n
 (clean (K:=K) (some .cell) v w (requestWire r++raw) rev out)
 (clean (some .request) (some false) w raw ((requestWire (padRequest w r)).reverse++rev) out):=by
 induction r generalizing rev v with
 | nil=>
   refine ⟨1,?_,?_⟩
   · simp [requestWire,unitClock]
   · exact ticks_one (markerStep .cell .coord .request rfl w false raw rev out v)
 | cons c r ih=>
   have h1:=ticks_one (markerStep (K:=K) .cell .coord .request rfl w true (cellWire c++(requestWire r++raw)) rev out v)
   obtain ⟨n,hn,h2⟩:=cellRun (K:=K) w c (requestWire r++raw) (true::rev) out (h c (by simp)) (some true)
   obtain ⟨m,hm,h3⟩:=ih ((cellWire (padCell w c)).reverse++true::rev) (fun x hx=>h x (by simp [hx])) (some false)
   have e:requestWire (padRequest w (c::r))=(true::cellWire (padCell w c))++requestWire (padRequest w r):=by
     change requestWire (padCell w c::padRequest w r)=_;rw [request_wire_cons]
   rw [request_wire_cons,e,List.reverse_append,List.reverse_cons,List.append_assoc]
   have H:=ticks_join (ticks_join h1 h2) h3
   refine ⟨_,?_,by simpa [List.append_assoc] using H⟩
   simp only [List.length_append,List.length_cons,Nat.mul_add,unitClock] at *
   omega

theorem inputRun (w:ℕ) (rs:List Request) (raw rev out:List Bool) (h:fitRequests w rs) (v:Register):
 ∃n≤unitClock w*(inputWire rs).length,Ticks (TM2.step machine) n
 (clean (K:=K) (some .request) v w (inputWire rs++raw) rev out)
 (clean (some .drain) (some false) w raw ((inputWire (padRequests w rs)).reverse++rev) out):=by
 induction rs generalizing rev v with
 | nil=>
   refine ⟨1,?_,?_⟩
   · simp [inputWire,unitClock]
   · exact ticks_one (markerStep .request .cell .drain rfl w false raw rev out v)
 | cons r rs ih=>
   have h1:=ticks_one (markerStep (K:=K) .request .cell .drain rfl w true (requestWire r++(inputWire rs++raw)) rev out v)
   obtain ⟨n,hn,h2⟩:=requestRun (K:=K) w r (inputWire rs++raw) (true::rev) out (h r (by simp)) (some true)
   obtain ⟨m,hm,h3⟩:=ih ((requestWire (padRequest w r)).reverse++true::rev) (fun x hx=>h x (by simp [hx])) (some false)
   have e:inputWire (padRequests w (r::rs))=(true::requestWire (padRequest w r))++inputWire (padRequests w rs):=by
     change inputWire (padRequest w r::padRequests w rs)=_;rw [input_wire_cons]
   rw [input_wire_cons,e,List.reverse_append,List.reverse_cons,List.append_assoc]
   have H:=ticks_join (ticks_join h1 h2) h3
   refine ⟨_,?_,by simpa [List.append_assoc] using H⟩
   simp only [List.length_append,List.length_cons,Nat.mul_add,unitClock] at *
   omega

def headerWire (fields:Fin K→List Bool) (j:ℕ):List Bool:=RawHeader.wireFrom fields j
def padFields (w:ℕ) (fields:Fin K→List Bool):Fin K→List Bool:=fun i=>fill w (fields i)
theorem headerWire_step (fields:Fin K→List Bool) (j:ℕ) (hj:j<K):
 headerWire fields j=FieldParse.wire (fields ⟨j,hj⟩)++headerWire fields (j+1):=by
 unfold headerWire RawHeader.wireFrom RawHeader.pending
 rw [List.drop_eq_getElem_cons (by simp;exact hj),List.getElem_ofFn]
 rfl

theorem headerRun (w:ℕ) (fields:Fin K→List Bool) (j:ℕ) (hj:j≤K) (raw rev out:List Bool) (h:∀i,(fields i).length≤w):
 ∃n≤(K-j)*(4*w+5),Ticks (TM2.step machine) n
 (clean (some (headerAt K j)) none w (headerWire fields j++raw) rev out)
 (clean (some .request) none w raw ((headerWire (padFields w fields) j).reverse++rev) out):=by
 by_cases hlt:j<K
 · let i:Fin K:=⟨j,hlt⟩
   obtain ⟨n,hn,h1⟩:=headerFieldRun i w (fields i) (headerWire fields (j+1)++raw) rev out (h i) none
   obtain ⟨m,hm,h2⟩:=headerRun w fields (j+1) (by omega) raw ((FieldParse.wire (fill w (fields i))).reverse++rev) out h
   rw [headerWire_step fields j hlt,headerWire_step (padFields w fields) j hlt,List.reverse_append,List.append_assoc]
   rw [headerAt,dite_eq_left hlt]
   have H:=ticks_join h1 h2
   refine ⟨_,?_,by simpa [List.append_assoc,padFields] using H⟩
   rw [show K-j=K-(j+1)+1 by omega,Nat.add_mul]
   omega
 · have he:j=K:=by omega
   subst j
   have hz (f:Fin K→List Bool):headerWire f K=[]:=by
     unfold headerWire RawHeader.wireFrom RawHeader.pending
     rw [List.drop_eq_nil_iff.mpr (by simp)];rfl
   simp [headerAt,hz]
   exact .nil _
termination_by K-j
decreasing_by omega

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
theorem drainStep (w:ℕ) (raw rev out:List Bool) (b:Bool) (v:Register):
 TM2.step machine (clean (K:=K) (some .drain) v w raw (b::rev) out)=
 some (clean (some .drain) (some b) w raw rev (b::out)):=by
 simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,clean,Function.update]
 all_goals funext j;cases j <;> rfl
theorem drainEnd (w:ℕ) (raw out:List Bool) (v:Register):
 TM2.step machine (clean (K:=K) (some .drain) v w raw [] out)=
 some (clean (some .done) none w raw [] out):=by
 simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,clean,Function.update]
theorem drainRun (w:ℕ) (raw rev out:List Bool) (v:Register):
 Ticks (TM2.step machine) (rev.length+1)
 (clean (K:=K) (some .drain) v w raw rev out)
 (clean (some .done) none w raw [] (rev.reverse++out)):=by
 induction rev generalizing out v with
 | nil=>exact ticks_one (drainEnd w raw out v)
 | cons b bs ih=>
   simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
     ticks_join (ticks_one (drainStep (K:=K) w raw bs out b v)) (ih (b::out) (some b))

def compactStream (fields:Fin K→List Bool) (rs:List Request):List Bool:=headerWire fields 0++inputWire rs
def paddedStream (w:ℕ) (fields:Fin K→List Bool) (rs:List Request):List Bool:=headerWire (padFields w fields) 0++inputWire (padRequests w rs)
def price (w:ℕ) (fields:Fin K→List Bool) (rs:List Request):ℕ:=
 K*(4*w+5)+unitClock w*(inputWire rs).length+(paddedStream w fields rs).length+2
theorem encoded (w:ℕ) (fields:Fin K→List Bool) (rs:List Request) (hf:∀i,(fields i).length≤w) (hr:fitRequests w rs):
 ∃n≤price w fields rs,Ticks (TM2.step machine) n (input K w (compactStream fields rs)) (output K w (paddedStream w fields rs)):=by
 obtain ⟨n,hn,h1⟩:=headerRun w fields 0 (by omega) (inputWire rs) [] [] hf
 simp only [Nat.sub_zero,List.append_nil] at h1 hn
 obtain ⟨m,hm,h2⟩:=inputRun (K:=K) w rs [] (headerWire (padFields w fields) 0).reverse [] hr none
 simp only [List.append_nil] at h2
 have e:(inputWire (padRequests w rs)).reverse++(headerWire (padFields w fields) 0).reverse=(paddedStream w fields rs).reverse:=by simp [paddedStream,List.reverse_append]
 rw [e] at h2
 have h3:=drainRun (K:=K) w [] (paddedStream w fields rs).reverse [] (some false)
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h3
 have h4:Ticks (TM2.step machine) 1 (clean (some (.done:Phase K)) none w [] [] (paddedStream w fields rs))
  (output K w (paddedStream w fields rs)):=ticks_one rfl
 have H:=ticks_join (ticks_join (ticks_join h1 h2) h3) h4
 exact ⟨_,by unfold price;omega,H⟩

end SharpSparseBases.Algorithm.Binary.CompactPad
