module
public import SharpSparseBases.AlgorithmMachineRawPadding
public import SharpSparseBases.AlgorithmMachineSingletonTape
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactPad
open Turing CountedStackCompiler ConditionalTM2
inductive Bank | width | saved | budget | len | stream | rev | out
 deriving DecidableEq,Repr,Fintype
inductive Kind (K:ℕ) | header (i:Fin K) | sparse deriving DecidableEq,Repr,Fintype
inductive Phase (K:ℕ)
 | reset (kind:Kind K) (restore:Bool)
 | headerCount (i:Fin K) | headerRead (i:Fin K) | headerFill (i:Fin K)
 | request | cell | coord | bitMarker | bit | bitFill | drain | done | error
 deriving DecidableEq,Repr,Fintype
instance (K:ℕ):Inhabited (Phase K):=⟨.done⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (K:ℕ):=TM2.Cfg Alphabet (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt Alphabet (Phase K) Register
variable {K:ℕ}
def go (q:Phase K):Stmt K:=.goto fun _=>q
def headerAt (K n:ℕ):Phase K:=if h:n<K then .reset (.header ⟨n,h⟩) false else .request
def startPayload (k:Kind K):Phase K:=match k with | .header i=>.headerCount i | .sparse=>.bitMarker
def emitPrefix (k:Kind K) (v:Bool) (next:Stmt K):Stmt K:=
 match k with | .header _=>.push .rev (fun _=>v) next | .sparse=>next
def copyMarker (yes no:Phase K):Stmt K:=.pop .stream (fun _ b=>b)
 (.branch Option.isSome (.push .rev (fun v=>v.getD false)
   (.goto fun v=>if v.getD false then yes else no)) (go .error))
def machine:Phase K→Stmt K
 | .reset k false=>.pop .width (fun _ b=>b) (.branch Option.isSome
    (.push .saved (fun b=>b.getD false) (.push .budget (fun _=>true) (emitPrefix k true (go (.reset k false)))))
    (go (.reset k true)))
 | .reset k true=>.pop .saved (fun _ b=>b) (.branch Option.isSome
    (.push .width (fun b=>b.getD false) (go (.reset k true)))
    (emitPrefix k false (go (startPayload k))))
 | .headerCount i=>.pop .stream (fun _ b=>b) (.branch (·=some true)
    (.push .len (fun _=>true) (go (.headerCount i))) (.branch (·=some false) (go (.headerRead i)) (go .error)))
 | .headerRead i=>.pop .len (fun _ b=>b) (.branch Option.isSome
    (.pop .budget (fun _ b=>b) (.branch Option.isSome
      (.pop .stream (fun _ b=>b) (.branch Option.isSome (.push .rev (fun b=>b.getD false) (go (.headerRead i))) (go .error)))
      (go .error))) (go (.headerFill i)))
 | .headerFill i=>.pop .budget (fun _ b=>b) (.branch Option.isSome (.push .rev (fun _=>false) (go (.headerFill i)))
    (go (headerAt K (i.val+1))))
 | .request=>copyMarker .cell .drain
 | .cell=>copyMarker .coord .request
 | .coord=>copyMarker (.reset .sparse false) .cell
 | .bitMarker=>.pop .stream (fun _ b=>b) (.branch (·=some true) (go .bit) (.branch (·=some false) (go .bitFill) (go .error)))
 | .bit=>.pop .budget (fun _ b=>b) (.branch Option.isSome
    (.pop .stream (fun _ b=>b) (.branch Option.isSome (.push .rev (fun _=>true) (.push .rev (fun b=>b.getD false) (go .bitMarker))) (go .error))) (go .error))
 | .bitFill=>.pop .budget (fun _ b=>b) (.branch Option.isSome
    (.push .rev (fun _=>true) (.push .rev (fun _=>false) (go .bitFill))) (.push .rev (fun _=>false) (go .coord)))
 | .drain=>.pop .rev (fun _ b=>b) (.branch Option.isSome (.push .out (fun b=>b.getD false) (go .drain)) (go .done))
 | .done | .error=>.load (fun _=>none) .halt
def owners (width saved budget len raw rev out:List Bool):Bank→List Bool
 | .width=>width | .saved=>saved | .budget=>budget | .len=>len | .stream=>raw | .rev=>rev | .out=>out
def cfg (q:Option (Phase K)) (v:Register) (width saved budget len raw rev out:List Bool):Cfg K:=
 ⟨q,v,owners width saved budget len raw rev out⟩
def clean (q:Option (Phase K)) (v:Register) (w:ℕ) (raw rev out:List Bool):Cfg K:=cfg q v (List.replicate w false) [] [] [] raw rev out
def input (K w:ℕ) (raw:List Bool):Cfg K:=clean (some (headerAt K 0)) none w raw [] []
def output (K w:ℕ) (out:List Bool):Cfg K:=clean none none w [] [] out
def fill (w:ℕ) (xs:List Bool):List Bool:=xs++List.replicate (w-xs.length) false
theorem stack_calls (q:Phase K):stackCalls (machine q)≤4:=by
 cases q with
 | reset k b=>cases k <;> cases b <;> simp [machine,stackCalls,emitPrefix,go]
 | headerCount i | headerRead i | headerFill i=>simp [machine,stackCalls,go]
 | _=>simp [machine,stackCalls,go,copyMarker]
end SharpSparseBases.Algorithm.Binary.CompactPad
