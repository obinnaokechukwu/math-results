module
public import SharpSparseBases.AlgorithmMachineGridAxisPrepareSource
public import SharpSparseBases.AlgorithmMachineGridTemplatePlan
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridProvision
open Turing ConditionalTM2 CountedStackCompiler StackLinker
inductive Bank (d:ℕ)
 | axis (k:GridAxisPrepare.Bank (d+2))
 | prod (k:GridNumericProducts.Bank (d+1))
 | fan (k:LocalRouteCopy.Bank (GridTemplatePlan.S (d+2)) (GridTemplatePlan.D (d+2)))
 | targets | quota | incidence | dense
deriving DecidableEq,Fintype
inductive Phase (d:ℕ)
 | axis (p:GridAxisPrepare.Phase (d+2))
 | prod (p:GridNumericProducts.Phase (d+1))
 | fan (p:GridFanoutTail.Phase (GridTemplatePlan.D (d+2)))
 | done
abbrev Alphabet {d:ℕ} (_:Bank d):=Bool
abbrev Reg:=Option Bool
abbrev Stmt d:=TM2.Stmt (Alphabet (d:=d)) (Phase d) Reg
abbrev Cfg d:=TM2.Cfg (Alphabet (d:=d)) (Phase d) Reg
def axisLayout (d:ℕ):Layout (GridAxisPrepare.Alphabet (H:=d+2)) (Alphabet (d:=d)):=⟨⟨Bank.axis,fun _ _ h=>Bank.axis.inj h⟩,fun _=>Equiv.refl Bool⟩
def prodSlot {d:ℕ}:GridNumericProducts.Bank (d+1)→Bank d
 | .count j=>.axis (.len j.succ) | .targets=>.targets | k=>.prod k
def prodLayout (d:ℕ):Layout (GridNumericProducts.Alphabet (K:=d+1)) (Alphabet (d:=d)):=⟨⟨prodSlot,by
  intro k l h;cases k <;> cases l <;> simp_all [prodSlot]⟩,fun _=>Equiv.refl Bool⟩
def srcSlot {d:ℕ}:GridTemplatePlan.Source (d+2)→Bank d
 | .size i=>.axis (.size i) | .len i=>.axis (.len i)
 | .targets=>.targets | .quota=>.quota | .nc=>.prod .templateWidth
theorem srcSlot_inj {d:ℕ}:Function.Injective (srcSlot (d:=d)):=by
  intro k l h;cases k <;> cases l <;> simp_all [srcSlot]
noncomputable def fanSlot {d:ℕ}:LocalRouteCopy.Bank (GridTemplatePlan.S (d+2)) (GridTemplatePlan.D (d+2))→Bank d
 | .source j=>srcSlot ((GridTemplatePlan.srcEquiv (d+2)).symm j)
 | k=>.fan k
noncomputable def unFan {d:ℕ}:Bank d→LocalRouteCopy.Bank (GridTemplatePlan.S (d+2)) (GridTemplatePlan.D (d+2))
 | .axis (.size i)=>.source (GridTemplatePlan.srcEquiv (d+2) (.size i))
 | .axis (.len i)=>.source (GridTemplatePlan.srcEquiv (d+2) (.len i))
 | .targets=>.source (GridTemplatePlan.srcEquiv (d+2) .targets)
 | .quota=>.source (GridTemplatePlan.srcEquiv (d+2) .quota)
 | .prod .templateWidth=>.source (GridTemplatePlan.srcEquiv (d+2) .nc)
 | .fan k=>k
 | _=>.work
theorem unFan_left {d:ℕ}:Function.LeftInverse (unFan (d:=d)) fanSlot:=by
  intro k
  cases k with
  | source j=>
    change unFan (srcSlot ((GridTemplatePlan.srcEquiv (d+2)).symm j))=.source j
    generalize hh:(GridTemplatePlan.srcEquiv (d+2)).symm j=x
    have h:GridTemplatePlan.srcEquiv (d+2) x=j:=by rw [←hh,Equiv.apply_symm_apply]
    cases x <;> exact congrArg LocalRouteCopy.Bank.source h
  | dest j | work=>rfl
noncomputable def fanLayout (d:ℕ):Layout (GridFanoutTail.Alphabet (S:=GridTemplatePlan.S (d+2)) (D:=GridTemplatePlan.D (d+2))) (Alphabet (d:=d)):=⟨⟨fanSlot,unFan_left.injective⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine (d:ℕ):Phase d→Stmt d
 | .axis p=>relocate (axisLayout d) Phase.axis (fun _=>.prod .seed) (GridAxisPrepare.machine p)
 | .prod p=>relocate (prodLayout d) Phase.prod (fun _=>.fan (.copy (.copy ⟨0,GridTemplatePlan.d_pos (d+2)⟩ .take))) (GridNumericProducts.machine (by omega : 0<d+1) p)
 | .fan p=>relocate (fanLayout d) Phase.fan (fun _=>.done) (GridFanoutTail.machine (GridTemplatePlan.route (by omega : 0<d+2)) GridTemplatePlan.trim p)
 | .done=>.halt
def tokens (n:ℕ):List Bool:=List.replicate n false
def inputOwners {d:ℕ} (sizes:Fin (d+2)→ℕ) (middle:Fin (d+2)→List ℕ) (C T:ℕ) (inc dense:List Bool):Bank d→List Bool
 | .axis k=>GridAxisPrepare.owners sizes (GridAxisPrepare.inWires middle) (fun _=>[]) k
 | .targets=>tokens C | .quota=>tokens T | .incidence=>inc | .dense=>dense | _=>[]
def axisOwners {d:ℕ} (sizes counts:Fin (d+2)→ℕ) (axes:Fin (d+2)→List ℕ) (C T:ℕ) (inc dense:List Bool):Bank d→List Bool
 | .axis k=>GridAxisPrepare.owners sizes (fun i=>UnaryRecordLookup.wire (axes i)) (fun i=>tokens (counts i)) k
 | .targets=>tokens C | .quota=>tokens T | .incidence=>inc | .dense=>dense | _=>[]
def productOwners {d:ℕ} (sizes counts:Fin (d+2)→ℕ) (axes:Fin (d+2)→List ℕ) (C T:ℕ) (inc dense:List Bool):Bank d→List Bool
 | .prod (.count _) | .prod .targets=>[]
 | .prod k=>
   let r:Fin (d+1)→ℕ:=fun i=>counts i.succ
   GridNumericProducts.owners r C (LocalAddressChain.ownerFrom (⟨0,by omega⟩:Fin (d+1)) false) (GridNumericProducts.L r) (GridNumericProducts.L r*C) (r (GridNumericProducts.Nidx (by omega))*C) k
 | k=>axisOwners sizes counts axes C T inc dense k
noncomputable def preparedOwners {d:ℕ} (sizes counts:Fin (d+2)→ℕ) (axes:Fin (d+2)→List ℕ) (C T:ℕ) (inc dense:List Bool):Bank d→List Bool
 | .fan (.dest j)=>tokens (GridTemplatePlan.destVal (by omega : 0<d+2) sizes counts C T (counts (Fin.last (d+1))*C) ((GridTemplatePlan.destEquiv (d+2)).symm j))
 | k=>productOwners sizes counts axes C T inc dense k
def cfg {d:ℕ} (p:Option (Phase d)) (v:Reg) (s:Bank d→List Bool):Cfg d:=⟨p,v,s⟩
theorem stack_calls (d:ℕ) (p:Phase d):stackCalls (machine d p)≤3:=by
  cases p with
  | axis p=>rw [machine,relocate_calls];exact GridAxisPrepare.stack_calls p
  | prod p=>rw [machine,relocate_calls];exact GridNumericProducts.stack_calls _ p
  | fan p=>rw [machine,relocate_calls];exact GridFanoutTail.stack_calls _ _ p
  | done=>simp [machine,stackCalls]
theorem axis_run {d:ℕ} (sizes:Fin (d+2)→ℕ) (middle:Fin (d+2)→List ℕ) (C T:ℕ) (inc dense:List Bool) (v:Reg):
    let axes:=GridAxisPrepare.outAxes sizes middle
    let counts:=fun i=>(axes i).length
    Ticks (TM2.step (machine d)) (GridAxisPrepare.priceFrom sizes middle ⟨0,by omega⟩)
      (cfg (some (.axis (.select ⟨0,by omega⟩))) v (inputOwners sizes middle C T inc dense))
      (cfg (some (.prod .seed)) none (axisOwners sizes counts axes C T inc dense)) :=by
  intro axes counts
  have h:=GridAxisPrepare.encoded (by omega : 0<d+2) sizes middle v
  have hr:Related (axisLayout d) Phase.axis (fun _=>.prod .seed)
      (GridAxisPrepare.cfg (some (.select ⟨0,by omega⟩)) v sizes (GridAxisPrepare.inWires middle) (fun _=>[]))
      (cfg (some (.axis (.select ⟨0,by omega⟩))) v (inputOwners sizes middle C T inc dense)) :=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (GridAxisPrepare.owners sizes (GridAxisPrepare.inWires middle) (fun _=>[]) k).map id=_;rw [List.map_id];rfl
  obtain ⟨s0,h0,hp,hf⟩:=halt_to_next (axisLayout d) Phase.axis (fun _=>.prod .seed) GridAxisPrepare.machine (machine d) (fun _=>rfl) h hr
  have he:s0=axisOwners sizes counts axes C T inc dense:=by
    funext k
    cases k with
    | axis j=>have hh:=congrFun hp j;change (s0 (.axis j)).map id=_ at hh;rw [List.map_id] at hh;exact hh
    | prod j | fan j | targets | quota | incidence | dense=>rw [hf _ (by intro j;cases j <;> simp [axisLayout])];rfl
  subst s0
  exact h0
def radCounts {d:ℕ} (counts:Fin (d+2)→ℕ):Fin (d+1)→ℕ:=fun j=>counts j.succ
theorem last_succ (d:ℕ):(GridNumericProducts.Nidx (by omega : 0<d+1)).succ=Fin.last (d+1):=by apply Fin.ext;rfl
def prodPrice {d:ℕ} (counts:Fin (d+2)→ℕ) (C:ℕ):ℕ:=
  let r:=radCounts counts
  GridNumericProducts.chainPrice (by omega) r+2+GridNumericProducts.mulPrice (GridNumericProducts.L r) C+
  GridNumericProducts.mulPrice (counts (Fin.last (d+1))) C+1
noncomputable def fanStart (d:ℕ):Phase d:=.fan (.copy (.copy ⟨0,GridTemplatePlan.d_pos (d+2)⟩ .take))
set_option linter.unusedSimpArgs false in
theorem prod_run {d:ℕ} (sizes counts:Fin (d+2)→ℕ) (axes:Fin (d+2)→List ℕ) (C T:ℕ) (inc dense:List Bool):
    Ticks (TM2.step (machine d)) (prodPrice counts C)
      (cfg (some (.prod .seed)) none (axisOwners sizes counts axes C T inc dense))
      (cfg (some (fanStart d)) none (productOwners sizes counts axes C T inc dense)) :=by
  let r:=radCounts counts
  let s:=axisOwners sizes counts axes C T inc dense
  let p:=GridNumericProducts.L r
  let active:=LocalAddressChain.ownerFrom (⟨0,by omega⟩:Fin (d+1)) false
  have hp:=GridNumericProducts.encoded (by omega : 0<d+1) r C none
  have hr:Related (prodLayout d) Phase.prod (fun _=>fanStart d) (GridNumericProducts.cfg (some .seed) none r C false 0 0 0)
      (cfg (some (.prod .seed)) none s):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change (s (prodSlot k)).map id=_;rw [List.map_id]
    cases k with
    | acc b=>cases b <;> rfl
    | _=>rfl
  obtain ⟨s0,h0,hp0,hf0⟩:=halt_to_next (prodLayout d) Phase.prod (fun _=>fanStart d) (GridNumericProducts.machine (by omega : 0<d+1)) (machine d) (fun _=>rfl) hp hr
  have hframe:∀k,(∀j,k≠prodSlot j)→s0 k=s k:=hf0
  have hget (k:GridNumericProducts.Bank (d+1)):s0 (prodSlot k)=GridNumericProducts.owners r C active p (p*C) (r (GridNumericProducts.Nidx (by omega))*C) k:=by
    have h:=congrFun hp0 k;change (s0 (prodSlot k)).map id=_ at h;rw [List.map_id] at h;exact h
  have he:s0=productOwners sizes counts axes C T inc dense:=by
    funext k
    by_cases hk:∃j,k=prodSlot j
    · obtain ⟨j,rfl⟩:=hk
      rw [hget]
      cases j <;> rfl
    · rw [hframe _ (by intro j h;exact hk ⟨j,h⟩)]
      cases k with
      | axis j=>rfl
      | prod j=>cases j with
        | acc b=>exact False.elim (hk ⟨.acc b,rfl⟩)
        | markWidth=>exact False.elim (hk ⟨.markWidth,rfl⟩)
        | templateWidth=>exact False.elim (hk ⟨.templateWidth,rfl⟩)
        | _=>rfl
      | targets | quota | incidence | dense | fan j=>rfl
  subst s0
  have hlast:r (GridNumericProducts.Nidx (by omega))=counts (Fin.last (d+1)):=by unfold r radCounts;rw [last_succ]
  simpa [prodPrice,radCounts,hlast,r,s,cfg] using h0
noncomputable def fanPrice {d:ℕ} (sizes counts:Fin (d+2)→ℕ) (C T:ℕ):ℕ:=
  LocalRouteCopy.priceFrom (GridTemplatePlan.route (by omega : 0<d+2)) ⟨0,GridTemplatePlan.d_pos (d+2)⟩
    (GridTemplatePlan.sourceWords sizes counts C T (counts (Fin.last (d+1))*C))+GridTemplatePlan.D (d+2)+1
theorem sourceSlot_val {d:ℕ} (sizes counts:Fin (d+2)→ℕ) (axes:Fin (d+2)→List ℕ) (C T:ℕ) (inc dense:List Bool)
    (j:GridTemplatePlan.Source (d+2)):
    productOwners sizes counts axes C T inc dense (srcSlot j)=tokens (GridTemplatePlan.sourceVal sizes counts C T (counts (Fin.last (d+1))*C) j):=by
  cases j with
  | size i | len i | targets | quota=>rfl
  | nc=>simp [productOwners,srcSlot,GridNumericProducts.owners,last_succ,GridTemplatePlan.sourceVal,GridNumericProducts.tokens,tokens]
set_option linter.unusedSimpArgs false in
theorem fan_run {d:ℕ} (sizes counts:Fin (d+2)→ℕ) (axes:Fin (d+2)→List ℕ) (C T:ℕ) (inc dense:List Bool):
    Ticks (TM2.step (machine d)) (fanPrice sizes counts C T+1)
      (cfg (some (fanStart d)) none (productOwners sizes counts axes C T inc dense))
      (cfg none none (preparedOwners sizes counts axes C T inc dense)):=by
  let s:=productOwners sizes counts axes C T inc dense
  let src:=GridTemplatePlan.sourceWords sizes counts C T (counts (Fin.last (d+1))*C)
  have h:=GridTemplatePlan.encoded (by omega : 0<d+2) sizes counts C T (counts (Fin.last (d+1))*C) none
  have hr:Related (fanLayout d) Phase.fan (fun _=>.done)
      (GridFanoutTail.cfg (some (.copy (.copy ⟨0,GridTemplatePlan.d_pos (d+2)⟩ .take))) none src (fun _=>[]))
      (cfg (some (fanStart d)) none s):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (s (fanSlot k)).map id=_;rw [List.map_id]
    cases k with
    | source j=>exact sourceSlot_val sizes counts axes C T inc dense ((GridTemplatePlan.srcEquiv (d+2)).symm j)
    | dest j | work=>rfl
  obtain ⟨s0,h0,hp,hf⟩:=halt_to_next (fanLayout d) Phase.fan (fun _=>.done) (GridFanoutTail.machine (GridTemplatePlan.route (by omega : 0<d+2)) GridTemplatePlan.trim) (machine d) (fun _=>rfl) h hr
  have hframe:∀k,(∀j,k≠fanSlot j)→s0 k=s k:=hf
  have hget (k:LocalRouteCopy.Bank (GridTemplatePlan.S (d+2)) (GridTemplatePlan.D (d+2))):s0 (fanSlot k)=
    LocalRouteCopy.owners src (fun j=>tokens (GridTemplatePlan.destVal (by omega : 0<d+2) sizes counts C T (counts (Fin.last (d+1))*C) ((GridTemplatePlan.destEquiv (d+2)).symm j))) k:=by
    have hh:=congrFun hp k;change (s0 (fanSlot k)).map id=_ at hh;rw [List.map_id] at hh;exact hh
  have he:s0=preparedOwners sizes counts axes C T inc dense:=by
    funext k
    by_cases hk:∃j,k=fanSlot j
    · obtain ⟨j,rfl⟩:=hk
      rw [hget]
      cases j with
      | source j=>
        change src j=preparedOwners sizes counts axes C T inc dense (srcSlot ((GridTemplatePlan.srcEquiv (d+2)).symm j))
        generalize hh:(GridTemplatePlan.srcEquiv (d+2)).symm j=x
        have hsrc:src j=tokens (GridTemplatePlan.sourceVal sizes counts C T (counts (Fin.last (d+1))*C) x):=by
          change GridTemplatePlan.tokens (GridTemplatePlan.sourceVal sizes counts C T (counts (Fin.last (d+1))*C) ((GridTemplatePlan.srcEquiv (d+2)).symm j))=_
          rw [hh];rfl
        rw [hsrc,←sourceSlot_val sizes counts axes C T inc dense x]
        cases x <;> rfl
      | dest j | work=>rfl
    · rw [hframe _ (by intro j h;exact hk ⟨j,h⟩)]
      cases k with
      | fan j=>cases j with
        | source j=>rfl
        | dest j=>exact False.elim (hk ⟨.dest j,rfl⟩)
        | work=>exact False.elim (hk ⟨.work,rfl⟩)
      | axis j | prod j | targets | quota | incidence | dense=>rfl
  subst s0
  have h1:TM2.step (machine d) (cfg (some .done) none (preparedOwners sizes counts axes C T inc dense))=some (cfg none none (preparedOwners sizes counts axes C T inc dense)):=rfl
  exact ticks_join h0 (ticks_one h1)
noncomputable def price {d:ℕ} (sizes counts:Fin (d+2)→ℕ) (middle:Fin (d+2)→List ℕ) (C T:ℕ):ℕ:=
  GridAxisPrepare.priceFrom sizes middle ⟨0,by omega⟩+prodPrice counts C+fanPrice sizes counts C T+1
theorem encoded {d:ℕ} (sizes:Fin (d+2)→ℕ) (middle:Fin (d+2)→List ℕ) (C T:ℕ) (inc dense:List Bool) (v:Reg):
    let axes:=GridAxisPrepare.outAxes sizes middle
    let counts:=fun i=>(axes i).length
    Ticks (TM2.step (machine d)) (price sizes counts middle C T)
      (cfg (some (.axis (.select ⟨0,by omega⟩))) v (inputOwners sizes middle C T inc dense))
      (cfg none none (preparedOwners sizes counts axes C T inc dense)) :=by
  intro axes counts
  have h0:=axis_run sizes middle C T inc dense v
  have h1:=prod_run sizes counts axes C T inc dense
  have h2:=fan_run sizes counts axes C T inc dense
  simpa [price,Nat.add_assoc] using ticks_join (ticks_join h0 h1) h2
end SharpSparseBases.Algorithm.Binary.GridProvision
