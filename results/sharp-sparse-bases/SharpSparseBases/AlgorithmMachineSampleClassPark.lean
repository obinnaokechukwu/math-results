module
public import SharpSparseBases.AlgorithmMachineSampleClassUnit
public import SharpSparseBases.AlgorithmMachineSampleClassGuard
public import SharpSparseBases.AlgorithmMachineAdaptiveClassAlias
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleClassPark
open Turing ConditionalTM2 StackLinker CountedStackCompiler
inductive Bank (d:ℕ) | guard (k:SampleClassGuard.Bank d) | flag
deriving DecidableEq,Fintype
abbrev Alphabet {d:ℕ} (_:Bank d):=Bool
def keep {d:ℕ} (k:SampleClassGuard.Bank d):Bool:=match k with
 | .cls j=>ClassRawQuery.keep j || decide (j=ClassRawQuery.denseKey (d+2))
 | .saved=>false
noncomputable abbrev K (d:ℕ):=Fintype.card (FiniteDrain.Scratch (@keep d))
inductive Phase (d:ℕ) | guard (q:SampleClassGuard.Phase d) | save | clear (q:FiniteDrain.Phase (K d)) | done
abbrev Reg:=Option Bool
abbrev Cfg d:=TM2.Cfg (Alphabet (d:=d)) (Phase d) Reg
abbrev Stmt d:=TM2.Stmt (Alphabet (d:=d)) (Phase d) Reg
def layout (d:ℕ):Layout (SampleClassGuard.Alphabet d) (Alphabet (d:=d)):=⟨⟨Bank.guard,fun _ _ h=>Bank.guard.inj h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine (d:ℕ):Phase d→Stmt d
 | .guard q=>relocate (layout d) .guard (fun _=>.save) (SampleClassGuard.machine q)
 | .save=>.push .flag (fun x=>x.getD false) (.goto fun _=>.clear (FiniteDrain.start (K d)))
 | .clear q=>relocate (layout d) .clear (fun _=>.done) (FiniteDrain.machine (FiniteDrain.scratchSlots (@keep d)) q)
 | .done=>.halt
def owners {d:ℕ} (s:SampleClassGuard.Bank d→List Bool) (f:List Bool):Bank d→List Bool
 | .guard k=>s k | .flag=>f
def input {d:ℕ} (r:Fin (d+2)→ℕ) (w v:ℕ) (req:List Recount.Request) (res:List Bool):Cfg d:=
  ⟨some (.guard (.cls (.prep (.copy (.read true))))),none,owners (SampleClassGuard.input r w v req res).stk []⟩
def parked {d:ℕ} (r:Fin (d+2)→ℕ) (w v:ℕ) (req:List Recount.Request) (res F:List Bool):SampleClassGuard.Bank d→List Bool
 | .cls k=>if k=ClassRawQuery.denseKey (d+2) then F else (ClassRawQuery.input r w v req res).stk k
 | .saved=>[]
def output {d:ℕ} (r:Fin (d+2)→ℕ) (w v:ℕ) (req:List Recount.Request) (res F:List Bool):Cfg d:=
  ⟨none,none,owners (parked r w v req res F) [F.any id]⟩
theorem stack_calls (d:ℕ) (p:Phase d):stackCalls (machine d p)≤4:=by
  cases p with
  | guard q=>rw [machine,relocate_calls];exact SampleClassGuard.stack_calls q
  | clear q=>rw [machine,relocate_calls];exact (FiniteDrain.stack_calls _ q).trans (by decide)
  | save | done=>simp [machine,stackCalls]
theorem project_owners {d:ℕ} (s:SampleClassGuard.Bank d→List Bool) (f:List Bool):
    project (layout d) (owners s f)=s:=by
  funext k;change (s k).map id=_;simp
theorem exactFrame {d:ℕ} (s z:SampleClassGuard.Bank d→List Bool) (f:List Bool) (u:Bank d→List Bool)
    (hp:project (layout d) u=z) (hf:∀j,(∀k,j≠(layout d).slot k)→u j=owners s f j):
    u=owners z f:=by
  funext j;cases j with
  | guard k=>have h:=congrFun hp k;change (u (.guard k)).map id=z k at h;simpa [owners] using h
  | flag=>exact hf _ (by intro j;simp [layout])
theorem run_clear {d:ℕ} (p:SampleClassGuard.Phase d) (s z:SampleClassGuard.Bank d→List Bool) (n L:ℕ) (flag:Bool)
    (h:Ticks (TM2.step SampleClassGuard.machine) n ⟨some p,none,s⟩ ⟨none,some flag,z⟩) (hL:Bounded s L):
    ∃ t≤n+Fintype.card (SampleClassGuard.Bank d)*(L+4*n+1)+3,
      Ticks (TM2.step (machine d)) t ⟨some (.guard p),none,owners s []⟩
        ⟨none,none,owners (fun k=>if keep k then z k else []) [flag]⟩:=by
  have hr:Related (layout d) Phase.guard (fun _=>.save)
      (⟨some p,none,s⟩:SampleClassGuard.Cfg d) ⟨some (.guard p),none,owners s []⟩:=⟨rfl,rfl,project_owners s []⟩
  obtain ⟨u,hu,hget,hframe⟩:=halt_to_next (layout d) Phase.guard (fun _=>.save)
    SampleClassGuard.machine (machine d) (fun _=>rfl) h hr
  have he:=exactFrame s z [] u hget hframe
  subst u
  have hsave:TM2.step (machine d) ⟨some .save,some flag,owners z []⟩=
      some ⟨some (.clear (FiniteDrain.start (K d))),some flag,owners z [flag]⟩:=by
    simp [machine,TM2.step,TM2.stepAux,owners]
    funext k;cases k <;> rfl
  obtain ⟨m,hm,out,hclear,hl,hv,hk⟩:=FiniteDrain.actual_clear_after (@keep d)
    SampleClassGuard.machine _ _ n L 4 h hL SampleClassGuard.stack_calls
  have hoe:out=⟨none,none,fun k=>if keep k then z k else []⟩:=by
    cases out;simp_all;funext k;exact hk k
  rw [hoe] at hclear
  have hrc:Related (layout d) Phase.clear (fun _=>.done)
      (FiniteDrain.cfg (some (FiniteDrain.start (K d))) (some flag) z)
      ⟨some (.clear (FiniteDrain.start (K d))),some flag,owners z [flag]⟩:=⟨rfl,rfl,project_owners z [flag]⟩
  obtain ⟨w,hw,hp,hf⟩:=halt_to_next (layout d) Phase.clear (fun _=>.done)
    (FiniteDrain.machine (FiniteDrain.scratchSlots (@keep d))) (machine d) (fun _=>rfl) hclear hrc
  have hwe:=exactFrame z (fun k=>if keep k then z k else []) [flag] w hp hf
  subst w
  have hend:TM2.step (machine d) ⟨some .done,none,owners (fun k=>if keep k then z k else []) [flag]⟩=
      some ⟨none,none,owners (fun k=>if keep k then z k else []) [flag]⟩:=rfl
  exact ⟨n+1+m+1,by rw [Nat.mul_comm 4 n];omega,ticks_join (ticks_join (ticks_join hu (ticks_one hsave)) hw) (ticks_one hend)⟩
theorem parked_eq {d:ℕ} (r:Fin (d+2)→ℕ) (w v:ℕ) (req:List Recount.Request) (res F:List Bool)
    (z:SampleClassGuard.Bank d→List Bool)
    (hF:z (SampleClassGuard.denseKey d)=F)
    (hRad:∀i,z (.cls (.radix i))=List.replicate (r i-1) false)
    (hAxis:∀i,z (.cls (.axis i))=List.replicate (r i) true)
    (hStatic:∀f,z (.cls (.static f))=TrialEvaluate.staticWords w 1 (CellClassify.zeroWeights (List.ofFn r).sum) req res f)
    (hTarget:z (.cls .target)=LevelMatch.tok v) (hUnit:z (.cls .unit)=bits w 1):
    (fun k=>if keep k then z k else [])=parked r w v req res F:=by
  funext k
  cases k with
  | saved=>rfl
  | cls k=>
    by_cases he:k=ClassRawQuery.denseKey (d+2)
    · subst k
      simp [keep,parked,SampleClassGuard.denseKey] at hF ⊢
      exact hF
    · simp only [parked,he,ite_false,keep,decide_false,Bool.or_false]
      cases k with
      | axis i=>exact hAxis i
      | radix i=>exact hRad i
      | unit=>exact hUnit
      | target=>exact hTarget
      | static f=>cases f <;> first | rfl | exact hStatic _
      | _=>rfl
def guardClock {d:ℕ} (r:Fin (d+2)→ℕ) (U w v:ℕ) (req:List Recount.Request) (res:List Bool):ℕ:=
  ClassRawQuery.price r U w v req res+2*(ClassDense.denseTable r res req v).length+4
def price {d:ℕ} (r:Fin (d+2)→ℕ) (U w v:ℕ) (req:List Recount.Request) (res:List Bool):ℕ:=
  let t:=guardClock r U w v req res
  t+Fintype.card (SampleClassGuard.Bank d)*(ClassRawQuery.inputSize U w v req res+4*t+1)+3
theorem input_bound {d:ℕ} (r:Fin (d+2)→ℕ) (U w v:ℕ) (hU:∀i,r i≤U) (req:List Recount.Request) (res:List Bool):
    Bounded (SampleClassGuard.input r w v req res).stk (ClassRawQuery.inputSize U w v req res):=by
  have h:=ClassRawQuery.input_bound r U w v hU req res
  intro k;cases k with
  | cls j=>exact h j
  | saved=>simp [SampleClassGuard.input]
theorem encoded {d:ℕ} (r:Fin (d+2)→ℕ) (hr:∀i,0<r i) (U w v:ℕ) (hU:∀i,r i≤U)
    (req:List Recount.Request) (res:List Bool)
    (ha:∀q∈req,∀c∈q,∀i ∈ c,i <(List.ofFn r).sum) (hres:req.length=res.length) (hw:0<w) (hc:res.length<2^w):
    ∃ n≤price r U w v req res,Ticks (TM2.step (machine d)) n (input r w v req res)
      (output r w v req res (ClassDense.denseTable r res req v)):=by
  obtain ⟨n,hn,z,h,hF,hRad,hAxis,hStatic,hTarget,hUnit⟩:=SampleClassGuard.encoded_query_guard_unit r hr U w v hU req res ha hres hw hc
  have hN:n≤guardClock r U w v req res:=hn
  obtain ⟨t,ht,hT⟩:=run_clear _ _ _ n _ _ h (input_bound r U w v hU req res)
  rw [parked_eq r w v req res _ z hF hRad hAxis hStatic hTarget hUnit] at hT
  refine ⟨t,ht.trans ?_,hT⟩
  dsimp [price]
  gcongr
end SharpSparseBases.Algorithm.Binary.SampleClassPark
