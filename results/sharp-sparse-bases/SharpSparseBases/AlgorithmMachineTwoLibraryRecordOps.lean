module
public import SharpSparseBases.AlgorithmMachineTwoLibraryOps

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoLibraryOps
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000
def capOutput (s:Bank→List Bool) (init pair:Bool) (l k w:ℕ):Bank→List Bool:=
  let ds:=if pair then [l,k,k] else [l,k]
  Function.update (Function.update s (base (.cap init pair)) (OdometerInit.capsWire ds))
    (base (.query init pair)) (AddressPair.degreeSingle w ds)
theorem caps_run (s:Bank→List Bool) (init pair:Bool) (l k w:ℕ)
    (hl:s (future init)=List.replicate l false) (hk:s (aux .markedCount)=List.replicate k false)
    (hw:s (base .zeroW)=bits w 0)
    (hc:s (base (.cap init pair))=[false]) (hq:s (base (.query init pair))=[false])
    (hs:∀ i:Fin 7,s (.work i)=[]) (hlt:l<2^w) (hkt:k<2^w):
    Ticks (TM2.step (machine (.caps init pair)))
      ((if pair then 2 else 1)*TwoFrameCoordinate.price k w+TwoFrameCoordinate.price l w+2)
      (cfg (some (start (.caps init pair))) s) (cfg none (capOutput s init pair l k w)):=by
  have h:=TwoFrameCaps.encoded pair l k w hlt hkt
  apply transfer (.caps init pair) (capsLayout init pair) Phase.caps TwoFrameCaps.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j
    cases j with
    | future=>simp [project,capsLayout,capsSlot,cfg,TwoFrameCaps.cfg,TwoFrameCaps.owners,hl]
    | marked=>simp [project,capsLayout,capsSlot,cfg,TwoFrameCaps.cfg,TwoFrameCaps.owners,hk]
    | child j=>cases j <;> simp [project,capsLayout,capsSlot,cfg,TwoFrameCaps.cfg,TwoFrameCaps.owners,TwoFrameCoordinate.owners,hw,hc,hq,hs]
  · funext j
    cases j with
    | future=>cases init <;> simp [project,capsLayout,capsSlot,capOutput,future,base,aux,TwoFrameCaps.owners,hl] <;> simpa [future,base,aux] using hl
    | marked=>simp [project,capsLayout,capsSlot,capOutput,base,aux,TwoFrameCaps.owners,hk];exact hk
    | child j=>cases j <;> simp [project,capsLayout,capsSlot,capOutput,base,TwoFrameCaps.owners,TwoFrameCoordinate.owners,hw,hs];exact hw
  · intro j hj
    unfold capOutput
    have h1:j≠base (.cap init pair):=hj (.child .cap)
    have h2:j≠base (.query init pair):=hj (.child .query)
    rw [Function.update_of_ne h2,Function.update_of_ne h1]
    rfl

def denomOutput (s:Bank→List Bool) (w:ℕ):Bank→List Bool:=
  Function.update (Function.update (Function.update s (.work 1) (OnesWire.oneRecord w)) (.work 2) [])
    (base .denomOne) (MultiplierProduct.wire w [1])
theorem denom_run (s:Bank→List Bool) (w:ℕ)
    (hw:s (base .zeroV)=List.replicate w false)
    (h0:s (.work 0)=[]) (h1:s (.work 1)=[false]) (h2:s (.work 2)=[false]) (h3:s (.work 3)=[])
    (ho:s (base .denomOne)=[false]) (hpos:0<w):
    ∃ n≤6*w+13,Ticks (TM2.step (machine .denom)) n (cfg (some (.denom .init)) s) (cfg none (denomOutput s w)):=by
  have h:=OnesWire.encoded w 1 hpos
  let n:=2*w+2+1*(2*(OnesWire.oneRecord w).length+4)+2
  have hn:n+1≤6*w+13:=by unfold n;rw [OnesWire.record_length];omega
  refine ⟨n+1,hn,?_⟩
  apply transfer .denom denomLayout Phase.denom OnesWire.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j
    cases j <;> simp [project,denomLayout,denomSlot,cfg,OnesWire.input,OnesWire.cfg,OnesWire.owners,hw,h0,h1,h2,h3,ho]
  · funext j
    have he:OnesWire.wire w 1=MultiplierProduct.wire w [1]:=OnesWire.wire_source w 1 hpos
    cases j <;> simp [project,denomLayout,denomSlot,denomOutput,base,OnesWire.owners,hw,h0,h3,he];exact hw
  · intro j hj
    unfold denomOutput
    have e1:j≠.work 1:=hj .record
    have e2:j≠.work 2:=hj .count
    have e3:j≠base .denomOne:=hj .out
    rw [Function.update_of_ne e3,Function.update_of_ne e2,Function.update_of_ne e1]
    rfl
end SharpSparseBases.Algorithm.Binary.TwoLibraryOps
