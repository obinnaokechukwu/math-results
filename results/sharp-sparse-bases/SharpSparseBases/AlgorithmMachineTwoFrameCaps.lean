module
public import SharpSparseBases.AlgorithmMachineTwoFrameCoordinate
public import SharpSparseBases.AlgorithmMachineTwoCountJobs
public import SharpSparseBases.AlgorithmMachineTwoTableLoopSource

/-! Actual static two or three coordinate cap and query records. The
runtime unary future count and k−1 are both preserved. Two (or three)
physical coordinate conversions prepend in reverse coordinate order. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoFrameCaps
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | future | marked | child (j:TwoFrameCoordinate.Bank) deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | coord (i:Fin 3) (q:TwoFrameCoordinate.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def slot (i:Fin 3):TwoFrameCoordinate.Bank→Bank
  | .count=>if i=0 then .future else .marked
  | j=>.child j
def layout (i:Fin 3):Layout TwoFrameCoordinate.Alphabet Alphabet:=
  ⟨⟨slot i,by intro a b h;by_cases hi:i=0 <;> cases a <;> cases b <;> first | rfl | (simp [slot,hi] at h)⟩,fun _=>Equiv.refl Bool⟩
def next (i:Fin 3):Phase:=
  if 0 < i.val then .coord ⟨i.val-1,by omega⟩ (.cap .start) else .done
def machine:Phase→Stmt
  | .coord i q=>relocate (layout i) (Phase.coord i) (fun _=>next i) (TwoFrameCoordinate.machine q)
  | .done=>.halt
def owners (l k w caps query:List Bool):Bank→List Bool
  | .future=>l | .marked=>k | .child .count=>[]
  | .child j=>TwoFrameCoordinate.owners [] w caps query [] [] j
def cfg (q:Option Phase) (l k w caps query:List Bool):Cfg:=
  ⟨q,none,owners l k w caps query⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | coord i q=>rw [machine,relocate_calls];exact TwoFrameCoordinate.stack_calls q
  | done=>decide
theorem one (i:Fin 3) (l k caps query:List Bool) (w:ℕ)
    (h:(if i=0 then l else k).length<2^w):
    let count:=if i=0 then l else k
    Ticks (TM2.step machine) (TwoFrameCoordinate.price count.length w)
      (cfg (some (.coord i (.cap .start))) l k (bits w 0) caps query)
      (cfg (some (next i)) l k (bits w 0)
        (CapRecordEmit.record count.length++caps)
        (true::CoeffLoad.bitField (bits w count.length)++query)):=by
  intro count
  let nextCaps:=CapRecordEmit.record count.length++caps
  let nextQuery:=true::CoeffLoad.bitField (bits w count.length)++query
  have hc:=TwoFrameCoordinate.encoded count caps query w h
  have hr:Related (layout i) (Phase.coord i) (fun _=>next i)
      (TwoFrameCoordinate.cfg (some (.cap .start)) count (bits w 0) caps query [] [])
      (cfg (some (.coord i (.cap .start))) l k (bits w 0) caps query):=by
    refine ⟨rfl,rfl,?_⟩;funext j
    cases j with
    | count=>by_cases hi:i=0 <;> simp [project,layout,slot,cfg,owners,TwoFrameCoordinate.cfg,TwoFrameCoordinate.owners,count,hi]
    | _=>simp [project,layout,slot,cfg,owners,TwoFrameCoordinate.cfg,TwoFrameCoordinate.owners]
  obtain ⟨z,hz,hp,hf⟩:=halt_to_next (layout i) (Phase.coord i) (fun _=>next i)
      TwoFrameCoordinate.machine machine (fun _=>rfl) hc hr
  have he:z=owners l k (bits w 0) nextCaps nextQuery:=by
    funext j
    cases j with
    | future=>
      by_cases hi:i=0
      · have h:=congrFun hp .count
        change (z (slot i .count)).map id=count at h
        rw [show slot i .count=.future from by simp [slot,hi],List.map_id] at h
        simpa [count,hi,owners] using h
      · exact hf .future (by intro j;change Bank.future≠slot i j;cases j <;> simp [slot,hi])
    | marked=>
      by_cases hi:i=0
      · exact hf .marked (by intro j;change Bank.marked≠slot i j;cases j <;> simp [slot,hi])
      · have h:=congrFun hp .count
        change (z (slot i .count)).map id=count at h
        rw [show slot i .count=.marked from by simp [slot,hi],List.map_id] at h
        simpa [count,hi,owners] using h
    | child j=>
      by_cases hj:j=.count
      · subst j
        exact hf (.child .count) (by intro j;change Bank.child .count≠slot i j;by_cases hi:i=0 <;> cases j <;> simp [slot,hi])
      · have h:=congrFun hp j
        change (z (slot i j)).map id=TwoFrameCoordinate.owners count (bits w 0) nextCaps nextQuery [] [] j at h
        cases j <;> first | exact (hj rfl).elim | simpa [slot,owners,TwoFrameCoordinate.owners] using h
  subst z;exact hz

theorem encoded (pair:Bool) (l k w:ℕ) (hl:l<2^w) (hk:k<2^w):
    let ds:=if pair then [l,k,k] else [l,k]
    Ticks (TM2.step machine) ((if pair then 2 else 1)*TwoFrameCoordinate.price k w+TwoFrameCoordinate.price l w+1)
      (cfg (some (.coord (if pair then 2 else 1) (.cap .start))) (List.replicate l false)
        (List.replicate k false) (bits w 0) [false] [false])
      (cfg none (List.replicate l false) (List.replicate k false) (bits w 0)
        (OdometerInit.capsWire ds) (AddressPair.degreeSingle w ds)):=by
  intro ds
  let a:=List.replicate l false
  let b:=List.replicate k false
  let c:=CapRecordEmit.record k++[false]
  let q:=true::CoeffLoad.bitField (bits w k)++[false]
  have h1:=one 1 a b [false] [false] w (by simpa [a,b] using hk)
  have h0:=one 0 a b c q w (by simpa [a,b] using hl)
  have t1:next 1=.coord 0 (.cap .start):=by decide
  have t0:next 0=.done:=rfl
  simp [a,b,t1,t0,show (1:Fin 3)≠0 from by decide] at h1 h0
  have he:∀ caps query,Ticks (TM2.step machine) 1 (cfg (some .done) a b (bits w 0) caps query)
      (cfg none a b (bits w 0) caps query):=fun _ _=>ticks_one rfl
  cases pair
  · have h:=ticks_join (ticks_join h1 h0) (he (CapRecordEmit.record l++c) (true::CoeffLoad.bitField (bits w l)++q))
    simpa [ds,a,b,c,q,OdometerInit.capsWire,OdometerInit.capRecord,CapRecordEmit.record,AddressPair.degreeSingle,List.append_assoc] using h
  · have h2:=one 2 a b [false] [false] w (by simpa [a,b] using hk)
    have h1':=one 1 a b c q w (by simpa [a,b] using hk)
    let c':=CapRecordEmit.record k++c
    let q':=true::CoeffLoad.bitField (bits w k)++q
    have h0':=one 0 a b c' q' w (by simpa [a,b] using hl)
    have t2:next 2=.coord 1 (.cap .start):=by decide
    simp [a,b,t2,t1,t0,show (1:Fin 3)≠0 from by decide,show (2:Fin 3)≠0 from by decide] at h2 h1' h0'
    have h:=ticks_join (ticks_join (ticks_join h2 h1') h0') (he (CapRecordEmit.record l++c') (true::CoeffLoad.bitField (bits w l)++q'))
    simp [ds,a,b,c,q,c',q',OdometerInit.capsWire,OdometerInit.capRecord,CapRecordEmit.record,AddressPair.degreeSingle,List.append_assoc,Nat.two_mul,Nat.add_assoc] at h ⊢
    exact h
end SharpSparseBases.Algorithm.Binary.TwoFrameCaps
